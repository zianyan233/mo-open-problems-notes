import OMAReductions.R_mo_456293_R1

open OMA.S_mo_456293
open scoped BigOperators

private abbrev Site (n : ℕ) := Fin n → ℤ

private noncomputable def radius {n : ℕ} (x : Site n) : ℝ :=
  10000 + ∑ i, (x i : ℝ) ^ 2

private noncomputable def potential {n : ℕ} (x : Site n) : ℝ :=
  radius x ^ (-(1 / 4) : ℝ)

private theorem radius_pos {n : ℕ} (x : Site n) : 0 < radius x := by
  unfold radius
  positivity

-- A quadratic upper bound on the inverse fourth root for a single step.
private theorem fourthRoot_bound (t : ℝ) (ht : 99 / 100 ≤ 1 + t) :
    (1 + t) ^ (-(1 / 4) : ℝ) ≤ 1 - t / 4 + t ^ 2 / 6 := by
  have hp : 0 < 1 + t := by linarith
  let r := (1 + t) ^ (1 / 4 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have h4 : r ^ 4 = 1 + t := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hlow : 99 / 100 ≤ r := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hr.le (by decide : 4 ≠ 0)
    nlinarith only [hh, h4, ht]
  have hpoly : 0 ≤ 2*r^7 + 4*r^6 + 6*r^5 + 8*r^4 + 3*r^3 - 2*r^2 - 7*r - 12 := by
    let v := r - 99 / 100
    have hv : 0 ≤ v := sub_nonneg.mpr hlow
    have he : r = v + 99 / 100 := by dsimp [v]; ring
    rw [he]
    ring_nf
    positivity
  rw [Real.rpow_neg hp.le]
  change r⁻¹ ≤ _
  rw [inv_le_iff_one_le_mul₀ hr]
  rw [show t = r ^ 4 - 1 by linarith only [h4]]
  nlinarith only [mul_nonneg (sq_nonneg (r-1)) hpoly]

private noncomputable def increment {n : ℕ} (x : Site n) (i : Fin n) (b : Bool) : ℝ :=
  1 + (if b then -2 else 2) * (x i : ℝ)

private theorem radius_step {n : ℕ} (x : Site n) (i : Fin n) (b : Bool) :
    radius (x - step (i,b)) = radius x + increment x i b := by
  have h (j : Fin n) :
      (((x - step (i,b)) j : ℤ) : ℝ)^2 =
        (x j : ℝ)^2 + (if j = i then increment x i b else 0) := by
    by_cases hj : j = i
    · subst j
      cases b <;> simp [step, increment] <;> ring
    · simp [step, hj]
  simp only [radius, h, Finset.sum_add_distrib]
  simp [add_assoc]

private theorem potential_step {n : ℕ} (x : Site n) (i : Fin n) (b : Bool) :
    potential (x - step (i,b)) ≤ potential x *
      (1 - (increment x i b / radius x) / 4 + (increment x i b / radius x)^2 / 6) := by
  have hR := radius_pos x
  have hi : (x i : ℝ)^2 ≤ ∑ j, (x j : ℝ)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j : ℝ)) (Finset.mem_univ i)
  have hbound : -(radius x) / 100 ≤ increment x i b := by
    cases b <;> simp [radius, increment] <;>
      nlinarith [sq_nonneg ((x i : ℝ) + 100), sq_nonneg ((x i : ℝ) - 100)]
  have ht : 99 / 100 ≤ 1 + increment x i b / radius x := by
    have := (le_div_iff₀ hR).mpr (show (-1 / 100 : ℝ) * radius x ≤ increment x i b by linarith)
    linarith
  have hfactor : radius x + increment x i b =
      radius x * (1 + increment x i b / radius x) := by field_simp
  unfold potential
  rw [radius_step, hfactor, Real.mul_rpow hR.le (by linarith)]
  exact mul_le_mul_of_nonneg_left (fourthRoot_bound _ ht) (Real.rpow_nonneg hR.le _)

private noncomputable def average {n : ℕ} (f : Site n → ℝ) (x : Site n) : ℝ :=
  (∑ s : Fin n × Bool, f (x - step s)) / (2 * n)

-- Summing the quadratic bounds uses the dimension only through 3 ≤ n.
private theorem average_lt {n : ℕ} (hn : 3 ≤ n) (x : Site n) :
    average potential x < potential x := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hR := radius_pos x
  have hP : 0 < potential x := Real.rpow_pos_of_pos hR _
  have hc (i : Fin n) : potential (x - step (i,true)) + potential (x - step (i,false)) ≤
      potential x * (2 - 1 / (2 * radius x) + 1 / (3 * radius x ^ 2) +
        (4 / (3 * radius x ^ 2)) * (x i : ℝ) ^ 2) := by
    have h := add_le_add (potential_step x i true) (potential_step x i false)
    simp only [increment, if_true, if_false, Bool.false_eq_true] at h
    calc
      _ ≤ _ := h
      _ = _ := by
        field_simp
        ring
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
  conv_rhs at hs => rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  unfold average
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  calc
    _ ≤ _ := hs
    _ < potential x * (2 * n) := by
      apply mul_lt_mul_of_pos_left _ hP
      have hsum : 0 ≤ ∑ i, (x i : ℝ)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have he : radius x = 10000 + ∑ i, (x i : ℝ)^2 := rfl
      field_simp
      rw [he]
      nlinarith only [hn', hsum,
        mul_nonneg (sub_nonneg.mpr hn') hsum]

private noncomputable def prob {n : ℕ} (k : ℕ) (x : Site n) : ℝ :=
  (walks n k x : ℝ) / (2 * n : ℝ)^k

private theorem prob_zero {n : ℕ} (x : Site n) :
    prob 0 x = if x = 0 then 1 else 0 := by
  classical
  by_cases h : x = 0 <;> simp [prob, walks, h, Ne.symm]

private theorem walks_succ {n : ℕ} (k : ℕ) (x : Site n) :
    walks n (k+1) x = ∑ s : Fin n × Bool, walks n k (x - step s) := by
  classical
  let F := fun w : Fin (k+1) → Fin n × Bool =>
    if ∑ j, step (w j) = x then (1 : ℕ) else 0
  calc
    _ = ∑ w, F w := by simp [F, walks]
    _ = ∑ p, F (Fin.consEquiv (fun _ : Fin (k+1) => Fin n × Bool) p) :=
      ((Fin.consEquiv _).sum_comp F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      simp [F, Fin.consEquiv, Fin.sum_univ_succ, walks, eq_sub_iff_add_eq, add_comm]

private theorem prob_succ {n : ℕ} (k : ℕ) (x : Site n) :
    prob (k+1) x = average (prob k) x := by
  unfold prob average
  rw [walks_succ, Nat.cast_sum, ← Finset.sum_div, pow_succ, div_div]

private theorem green_summable {n : ℕ} (hn : 3 ≤ n) (z : Site n) :
    Summable (fun k => prob k z) := by
  classical
  let c := potential (0 : Site n) - average potential (0 : Site n)
  have hc : 0 < c := sub_pos.mpr (average_lt hn 0)
  have hn' : 0 < (2 * n : ℝ) := by
    have : 0 < n := by omega
    positivity
  let B := fun x : Site n => potential x / c
  have hB (x : Site n) : prob 0 x + average B x ≤ B x := by
    rw [prob_zero]
    have hav : average B x = average potential x / c := by
      simp only [average, B, ← Finset.sum_div]
      ring
    rw [hav]
    change (if x = 0 then 1 else 0) + average potential x / c ≤ potential x / c
    by_cases hx : x = 0
    · subst x
      have hu : (1 : ℝ) = (potential (0 : Site n) - average potential 0) / c :=
        (div_self hc.ne').symm
      rw [if_pos rfl, hu, sub_div]
      linarith
    · simp [hx, (div_le_div_iff_of_pos_right hc).2 (average_lt hn x).le]
  have bound (m : ℕ) (x : Site n) : ∑ k ∈ Finset.range m, prob k x ≤ B x := by
    induction m generalizing x with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact div_nonneg (Real.rpow_nonneg (radius_pos x).le _) hc.le
    | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [prob_succ, average, ← Finset.sum_div]
      rw [Finset.sum_comm, add_comm]
      apply le_trans _ (hB x)
      apply add_le_add_right
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun s _ => ih (x - step s))) hn'.le
  exact summable_of_sum_range_le (fun k => by unfold prob; positivity) (fun m => bound m z)

private def reachable {n : ℕ} (x : Site n) : Prop :=
  ∃ (k : ℕ) (w : Fin k → Fin n × Bool), ∑ j, step (w j) = x

private theorem reachable_add {n : ℕ} {x y : Site n} (hx : reachable x) (hy : reachable y) :
    reachable (x + y) := by
  obtain ⟨k, w, hw⟩ := hx
  obtain ⟨l, v, hv⟩ := hy
  exact ⟨k+l, Fin.append w v, by simp [Fin.sum_univ_add, hw, hv]⟩

private theorem reachable_single {n : ℕ} (i : Fin n) (a : ℤ) :
    reachable (Pi.single i a : Site n) := by
  cases a with
  | ofNat k =>
    refine ⟨k, fun _ => (i,true), ?_⟩
    ext j
    by_cases h : j = i <;> simp [step, h]
  | negSucc k =>
    refine ⟨k+1, fun _ => (i,false), ?_⟩
    ext j
    by_cases h : j = i <;> simp [step, h, Int.negSucc_eq]

private theorem all_reachable {n : ℕ} (x : Site n) : reachable x := by
  classical
  have h (s : Finset (Fin n)) : reachable (∑ i ∈ s, Pi.single i (x i) : Site n) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Fin.elim0, by simp⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact reachable_add (reachable_single i _) ih
  simpa only [Finset.univ_sum_single] using h Finset.univ

theorem OMA.solution : OMA.R_mo_456293_R1.H2 := by
  intro n hn x y hxy
  rw [d, if_neg hxy]
  apply Real.rpow_pos_of_pos
  obtain ⟨k, w, hw⟩ := all_reachable (x-y)
  have hk : 0 < walks n k (x-y) :=
    Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have hn' : 0 < n := by omega
  exact (green_summable hn (x-y)).tsum_pos (fun j => by unfold prob; positivity) k
    (by unfold prob; positivity)
