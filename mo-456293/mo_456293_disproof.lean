import OMAStatements.S_mo_456293

open OMA.S_mo_456293
open Finset

namespace LatticeFour

private abbrev V := Fin 4 → ℤ
private abbrev S := Fin 4 × Bool

private def delta (x : V) : ℚ := if x = 0 then 1 else 0

private def move (x : V) (i : Fin 4) (t : ℤ) : V :=
  Function.update x i (x i + t)

private def avg (f : V → ℚ) (x : V) : ℚ :=
  (∑ i, (f (move x i (-1)) + f (move x i 1))) / 8

private lemma shift (x : V) (i : Fin 4) (b : Bool) :
    x - step (i,b) = move x i (if b then -1 else 1) := by
  ext j
  by_cases h : j = i
  · subst j
    cases b <;> simp [step, move, sub_eq_add_neg]
  · cases b <;> simp [step, move, h]

private def prob (k : ℕ) (x : V) : ℚ := (walks 4 k x : ℚ) / 8 ^ k

private lemma walks_next (k : ℕ) (x : V) :
    walks 4 (k+1) x = ∑ a : S, walks 4 k (x - step a) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (k+1) => S)
  have ind (l : ℕ) (y : V) : walks 4 l y =
      ∑ w : Fin l → S, if ∑ j, step (w j) = y then 1 else 0 := by
    rw [Finset.sum_boole]
    rfl
  simp_rw [ind]
  rw [← e.sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro w _
  change (if ∑ j, step ((Fin.cons (α := fun _ => S) a w) j) = x then 1 else 0) = _
  rw [Fin.sum_univ_succ]
  simp [eq_sub_iff_add_eq, add_comm]

private lemma prob_next (k : ℕ) (x : V) : prob (k+1) x = avg (prob k) x := by
  unfold prob avg
  rw [walks_next, Nat.cast_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, shift, Bool.false_eq_true, ↓reduceIte]
  simp only [← add_div, ← Finset.sum_div, div_div, pow_succ]

private lemma prob_zero (x : V) : prob 0 x = delta x := by
  classical
  by_cases h : x = 0 <;> simp [prob, walks, delta, h, eq_comm]

private def visits (k : ℕ) (x : V) : ℚ := ∑ j ∈ range k, prob j x

private lemma visits_next (k : ℕ) (x : V) :
    visits (k+1) x = delta x + avg (visits k) x := by
  unfold visits
  rw [Finset.sum_range_succ', prob_zero, add_comm]
  congr 1
  simp_rw [prob_next]
  unfold avg
  simp only [← Finset.sum_div, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]

private lemma visits_nonneg (k : ℕ) (x : V) : 0 ≤ visits k x := by
  unfold visits prob
  positivity

private lemma avg_mono {f g : V → ℚ} (h : ∀ x, f x ≤ g x) (x : V) :
    avg f x ≤ avg g x := by
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => add_le_add (h _) (h _))) (by norm_num)

private lemma avg_add_const (f : V → ℚ) (c : ℚ) (x : V) :
    avg (fun y => f y + c) x = avg f x + c := by
  simp [avg, Fin.sum_univ_four]
  ring

-- External radial bound. In four dimensions the eight-neighbor mean of
-- 1 / (2 + |x|²) is at most its value at the center.
private def radius (x : V) : ℚ := ∑ i, (x i : ℚ)^2
private def outside (x : V) : ℚ := 1 / (radius x + 2) / 4

private lemma coord_le (x : V) (i : Fin 4) : (x i : ℚ)^2 ≤ radius x :=
  Finset.single_le_sum (fun j _ => sq_nonneg (x j : ℚ)) (mem_univ i)

private lemma radius_move (x : V) (i : Fin 4) (t : ℤ) :
    radius (move x i t) = radius x + 2 * (x i : ℚ) * t + (t : ℚ)^2 := by
  unfold radius
  rw [← Finset.sum_erase_add _ _ (mem_univ i), ← Finset.sum_erase_add _ _ (mem_univ i)]
  have h : (∑ j ∈ univ.erase i, ((move x i t) j : ℚ)^2) =
      ∑ j ∈ univ.erase i, (x j : ℚ)^2 := by
    apply sum_congr rfl
    intro j hj
    simp [move, (mem_erase.mp hj).1]
  rw [h]
  simp [move]
  ring

private lemma radial_pair (r v : ℚ) (h : v^2 ≤ r) :
    1 / (r+3-2*v) / 4 + 1 / (r+3+2*v) / 4 ≤
    (1 / (2*(r+3))) * (1 + 4*v^2/((r+3)^2-4*r)) := by
  have hr : 0 ≤ r := (sq_nonneg _).trans h
  have hm : 0 < r+3-2*v := by nlinarith [sq_nonneg (v-1)]
  have hp : 0 < r+3+2*v := by nlinarith [sq_nonneg (v+1)]
  have hd : 0 < (r+3)^2-4*r := by nlinarith [sq_nonneg r]
  have he : (r+3)^2-4*r ≤ (r+3)^2-4*v^2 := by linarith
  calc
    _ = (1 / (2*(r+3))) * (1 + 4*v^2/((r+3)^2-4*v^2)) := by
      rw [show (r+3)^2-4*v^2 = (r+3-2*v)*(r+3+2*v) by ring]
      have hr' : 0 < r+3 := by linarith
      field_simp
      ring
    _ ≤ _ := by gcongr

private lemma outside_mean (x : V) : avg outside x ≤ outside x := by
  let r := radius x
  have hr : 0 ≤ r := by dsimp [r, radius]; positivity
  let D := (r+3)^2-4*r
  have hD : 0 < D := by dsimp [D]; nlinarith [sq_nonneg r]
  have hp (i : Fin 4) : outside (move x i (-1)) + outside (move x i 1) ≤
      (1 / (2*(r+3))) * (1 + 4*(x i : ℚ)^2/D) := by
    unfold outside
    rw [radius_move, radius_move]
    convert radial_pair r (x i) (coord_le x i) using 1
    push_cast
    dsimp [r,D]
    ring
  have he : (∑ i, (1 / (2*(r+3))) * (1 + 4*(x i : ℚ)^2/D)) =
      (1 / (2*(r+3))) * (4 + 4*r/D) := by
    rw [← mul_sum, sum_add_distrib, ← sum_div, ← mul_sum]
    norm_num [r, radius]
  unfold avg outside
  calc
    _ ≤ _ := div_le_div_of_nonneg_right (sum_le_sum (fun i _ => hp i)) (by norm_num : (0:ℚ) ≤ 8)
    _ = _ := congrArg (fun v : ℚ => v / 8) he
    _ ≤ 1 / (r+2) / 4 := by
      have h2 : 0 < r+2 := by linarith
      have h3 : 0 < r+3 := by linarith
      field_simp
      dsimp [D]
      nlinarith

private abbrev N := Fin 4 → ℕ
private def magn (x : V) : N := fun i => (x i).natAbs
private def nrad (x : N) : ℕ := ∑ i, (x i)^2
private def fourth (x : N) : ℕ := ∑ i, (x i)^4

-- Numerators in units of one billionth. The squared and fourth moments
-- distinguish the coordinate-permutation orbits within squared radius 42.
private def interior (s t : ℕ) : ℕ × ℕ :=
  match s with
  | 0 => (1234782690, 1240266536)
  | 1 => (234829666, 240266526)
  | 2 => (97134209, 102517130)
  | 3 => (57321791, 62672082)
  | 4 => match t with
    | 16 => (61425267, 66762809)
    | 4 => (40199050, 45527435)
    | _ => (0, 0)
  | 5 => (39141351, 44457791)
  | 6 => (28955137, 34256772)
  | 7 => (23092412, 28382767)
  | 8 => (21507441, 26789610)
  | 9 => match t with
    | 81 => (21822749, 27089119)
    | 33 => (17713193, 22987365)
    | _ => (0, 0)
  | 10 => match t with
    | 82 => (17306057, 22565613)
    | 34 => (15083618, 20351083)
    | _ => (0, 0)
  | 11 => (14471814, 19726166)
  | 12 => match t with
    | 48 => (12052674, 17309623)
    | 84 => (12461016, 17711061)
    | _ => (0, 0)
  | 13 => match t with
    | 97 => (11479278, 16725881)
    | 49 => (10624680, 15876965)
    | _ => (0, 0)
  | 14 => (10048173, 15291948)
  | 15 => (8916296, 14157193)
  | 16 => match t with
    | 256 => (9355381, 14556382)
    | 64 => (7825296, 13067500)
    | _ => (0, 0)
  | 17 => match t with
    | 257 => (8145602, 13347371)
    | 113 => (7350608, 12586960)
    | _ => (0, 0)
  | 18 => match t with
    | 162 => (6911346, 12142167)
    | 258 => (7212118, 12415234)
    | 114 => (6628565, 11861757)
    | _ => (0, 0)
  | 19 => match t with
    | 163 => (6212482, 11443704)
    | 259 => (6451412, 11655564)
    | _ => (0, 0)
  | 20 => match t with
    | 272 => (5935137, 11141783)
    | 164 => (5615065, 10846503)
    | _ => (0, 0)
  | 21 => match t with
    | 273 => (5341580, 10551040)
    | 129 => (5029064, 10258014)
    | _ => (0, 0)
  | 22 => match t with
    | 178 => (4693704, 9919527)
    | 274 => (4831538, 10041409)
    | _ => (0, 0)
  | 23 => (4270421, 9493921)
  | 24 => (4023147, 9239510)
  | 25 => match t with
    | 625 => (4161741, 9277633)
    | 337 => (3746712, 8955341)
    | 289 => (3661426, 8869812)
    | _ => (0, 0)
  | 26 => match t with
    | 626 => (3732884, 8854172)
    | 338 => (3389175, 8605478)
    | 194 => (3249228, 8478383)
    | _ => (0, 0)
  | 27 => match t with
    | 627 => (3359560, 8487678)
    | 243 => (3012481, 8232389)
    | 339 => (3065596, 8291154)
    | _ => (0, 0)
  | 28 => match t with
    | 628 => (3029721, 8163440)
    | 244 => (2734990, 7956077)
    | 304 => (2781962, 7976114)
    | _ => (0, 0)
  | 29 => match t with
    | 641 => (2752757, 7901431)
    | 353 => (2545101, 7759141)
    | _ => (0, 0)
  | 30 => match t with
    | 642 => (2470446, 7631467)
    | 354 => (2310081, 7513640)
    | _ => (0, 0)
  | 31 => match t with
    | 643 => (2220799, 7385576)
    | 259 => (2001409, 7267881)
    | _ => (0, 0)
  | 32 => (1972657, 7143111)
  | 33 => match t with
    | 513 => (1729706, 6942085)
    | 657 => (1744873, 6969053)
    | 369 => (1698659, 6893675)
    | _ => (0, 0)
  | 34 => match t with
    | 706 => (1603934, 6793676)
    | 418 => (1517886, 6729431)
    | 514 => (1465150, 6761431)
    | 658 => (1580433, 6770937)
    | _ => (0, 0)
  | 35 => match t with
    | 707 => (1412132, 6610129)
    | 419 => (1353076, 6555503)
    | _ => (0, 0)
  | 36 => match t with
    | 1296 => (1547986, 6539571)
    | 528 => (1202414, 6415199)
    | 708 => (1219486, 6441571)
    | 324 => (1000494, 6411729)
    | _ => (0, 0)
  | 37 => match t with
    | 1297 => (1370784, 6356148)
    | 529 => (1066511, 6256888)
    | 673 => (1150910, 6260353)
    | _ => (0, 0)
  | 38 => match t with
    | 1298 => (1203717, 6187951)
    | 722 => (918477, 6136621)
    | 434 => (843796, 6113339)
    | _ => (0, 0)
  | 39 => match t with
    | 1299 => (1050210, 6032114)
    | 723 => (823632, 5988950)
    | _ => (0, 0)
  | 40 => match t with
    | 1312 => (872807, 5895869)
    | 544 => (691144, 5842928)
    | _ => (0, 0)
  | 41 => match t with
    | 881 => (686121, 5732891)
    | 1313 => (715099, 5761172)
    | 593 => (668382, 5709070)
    | _ => (0, 0)
  | 42 => match t with
    | 882 => (478389, 5622235)
    | 1314 => (587523, 5633302)
    | 594 => (555009, 5591515)
    | 738 => (561982, 5597938)
    | _ => (0, 0)
  | _ => (0, 0)

private def hi (x : N) : ℚ :=
  if nrad x ≤ 42 then ((interior (nrad x) (fourth x)).2 : ℚ) / 1000000000
  else 1 / ((nrad x : ℚ) + 2) / 4
private def lo (x : N) : ℚ :=
  if nrad x ≤ 42 then ((interior (nrad x) (fourth x)).1 : ℚ) / 1000000000 else 0
private def upper (x : V) := hi (magn x)
private def lower (x : V) := lo (magn x)

private lemma radius_cast (x : V) : (nrad (magn x) : ℚ) = radius x := by
  simp [nrad, magn, radius, Nat.cast_natAbs, Int.cast_abs, sq_abs]

private def nmean (f : N → ℚ) (x : N) : ℚ :=
  (∑ i, (f (Function.update x i ((x i : ℤ)-1).natAbs) +
         f (Function.update x i (x i + 1)))) / 8

private lemma magn_move (x : V) (i : Fin 4) (t : ℤ) :
    magn (move x i t) = Function.update (magn x) i ((x i+t).natAbs) := by
  ext j
  by_cases h : j=i <;> simp [magn, move, h]

private lemma lift_mean (f : N → ℚ) (x : V) :
    avg (fun y => f (magn y)) x = nmean f (magn x) := by
  unfold avg nmean
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [magn_move, magn_move]
  change _ = f (Function.update (magn x) i (((x i).natAbs : ℤ)-1).natAbs) +
    f (Function.update (magn x) i ((x i).natAbs+1))
  generalize (x i) = v
  cases v with
  | ofNat n => congr 1
  | negSucc n =>
    have ha : (Int.negSucc n + 1).natAbs = (((Int.negSucc n).natAbs : ℤ)-1).natAbs := by omega
    have hb : (Int.negSucc n + -1).natAbs = (Int.negSucc n).natAbs+1 := by omega
    rw [ha, hb, add_comm]

private def origin (x : N) : ℚ := if nrad x = 0 then 1 else 0

private lemma delta_eq (x : V) : delta x = origin (magn x) := by
  have h : nrad (magn x) = 0 ↔ x = 0 := by
    constructor
    · intro h
      ext i
      have h' := coord_le x i
      rw [← radius_cast, h, Nat.cast_zero] at h'
      have : (x i : ℚ) = 0 := by nlinarith [sq_nonneg (x i : ℚ)]
      exact_mod_cast this
    · rintro rfl
      simp [nrad, magn]
  simp only [origin, delta, h]

private def localTest (x : N) : Prop :=
  0 ≤ hi x ∧ lo x ≤ 2 ∧
  (lo x ≠ 0 → lo x + 1/10000000 ≤ origin x + nmean lo x) ∧
  origin x + nmean hi x ≤ hi x

private instance (x : N) : Decidable (localTest x) := by unfold localTest; infer_instance

private lemma perm_rad (x : N) (e : Equiv.Perm (Fin 4)) : nrad (x ∘ e) = nrad x :=
  Equiv.sum_comp e (fun i => x i ^ 2)

private lemma perm_fourth (x : N) (e : Equiv.Perm (Fin 4)) : fourth (x ∘ e) = fourth x :=
  Equiv.sum_comp e (fun i => x i ^ 4)

private lemma perm_hi (x : N) (e : Equiv.Perm (Fin 4)) : hi (x ∘ e) = hi x := by
  simp only [hi, perm_rad, perm_fourth]

private lemma perm_lo (x : N) (e : Equiv.Perm (Fin 4)) : lo (x ∘ e) = lo x := by
  simp only [lo, perm_rad, perm_fourth]

private lemma perm_mean (f : N → ℚ) (hf : ∀ x (e : Equiv.Perm (Fin 4)), f (x ∘ e) = f x)
    (x : N) (e : Equiv.Perm (Fin 4)) : nmean f (x ∘ e) = nmean f x := by
  unfold nmean
  congr 1
  conv_rhs => rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro i _
  have he (v : ℕ) : Function.update (x ∘ e) i v = (Function.update x (e i) v) ∘ e := by
    simp [Function.update_comp_equiv]
  simp only [Function.comp_apply, he, hf]

private lemma perm_test (x : N) (e : Equiv.Perm (Fin 4)) : localTest (x ∘ e) ↔ localTest x := by
  simp only [localTest, origin, perm_hi, perm_lo, perm_rad, perm_mean hi perm_hi,
    perm_mean lo perm_lo]

-- Signed coordinate permutations reduce the cube check to 330 representatives.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma sorted_box :
    ∀ a b c d : Fin 8, a ≤ b → b ≤ c → c ≤ d → localTest ![a.val,b.val,c.val,d.val] := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

private lemma small_box (x : N) (h : ∀ i, x i < 8) : localTest x := by
  let e := Tuple.sort x
  let a (i : Fin 4) : Fin 8 := ⟨x (e i), h _⟩
  have he := Tuple.monotone_sort x
  have hx : ![(a 0).val, (a 1).val, (a 2).val, (a 3).val] = x ∘ e := by
    ext i
    fin_cases i <;> rfl
  apply (perm_test x e).1
  rw [← hx]
  exact sorted_box _ _ _ _ (he (show (0:Fin 4) ≤ 1 by decide))
    (he (show (1:Fin 4) ≤ 2 by decide)) (he (show (2:Fin 4) ≤ 3 by decide))

private lemma large_radius {x : V} {i : Fin 4} (h : 7 ≤ (x i).natAbs) :
    42 < nrad (magn x) := by
  have h1 := Nat.pow_le_pow_left h 2
  have h2 : (x i).natAbs^2 ≤ nrad (magn x) :=
    Finset.single_le_sum (fun j _ => Nat.zero_le ((magn x j)^2)) (mem_univ i)
  omega

private lemma after_step {v : ℤ} (h : 8 ≤ v.natAbs) {t : ℤ} (ht : t = -1 ∨ t = 1) :
    7 ≤ (v+t).natAbs := by
  rcases ht with rfl | rfl <;> omega

private lemma global_bounds (x : V) :
    0 ≤ upper x ∧ lower x ≤ 2 ∧
    (lower x ≠ 0 → lower x + 1/10000000 ≤ delta x + avg lower x) ∧
    delta x + avg upper x ≤ upper x := by
  by_cases hb : ∀ i, (x i).natAbs < 8
  · have ht := small_box (magn x) hb
    rw [show avg lower x = _ from lift_mean lo x, show avg upper x = _ from lift_mean hi x, delta_eq]
    exact ht
  · push Not at hb
    obtain ⟨i,hi'⟩ := hb
    have h0 := large_radius (i := i) (by omega : 7 ≤ (x i).natAbs)
    have ha (j : Fin 4) (t : ℤ) (ht : t = -1 ∨ t = 1) :
        42 < nrad (magn (move x j t)) := by
      apply large_radius (i := i)
      by_cases hij : i = j
      · subst j
        simpa [move] using (after_step hi' ht)
      · simp [move, hij]
        omega
    have he (y : V) (h : 42 < nrad (magn y)) : upper y = outside y := by
      simp [upper, hi, not_le.mpr h, outside, radius_cast]
    have hav : avg upper x = avg outside x := by
      unfold avg
      apply congrArg (fun v : ℚ => v/8)
      apply sum_congr rfl
      intro j _
      rw [he _ (ha j _ (Or.inl rfl)), he _ (ha j _ (Or.inr rfl))]
    have hd : delta x = 0 := by
      rw [delta_eq]
      simp [origin, show nrad (magn x) ≠ 0 by omega]
    rw [he x h0, hav, hd]
    simp only [lower, lo, if_neg (not_le.mpr h0), ne_eq, not_true_eq_false,
      false_implies, true_and, zero_add]
    exact ⟨by unfold outside radius; positivity, by norm_num, outside_mean x⟩

-- This bound holds at every truncation. Subtracting any finite sum therefore
-- bounds the entire remaining tail by upper x minus that sum.
private lemma upper_visits (k : ℕ) (x : V) : visits k x ≤ upper x := by
  induction k generalizing x with
  | zero => simpa [visits] using (global_bounds x).1
  | succ k ih =>
    rw [visits_next]
    apply le_trans (b := delta x + avg upper x) _ (global_bounds x).2.2.2
    exact add_le_add_right (avg_mono (f := visits k) (g := upper) ih x) (delta x)

-- A positive table entry has at least 1/10^7 slack in the lower comparison.
-- Thus 20 million iterations suffice even from the uniform starting error 2.
private lemma lower_visits (k : ℕ) (hk : k ≤ 20000000) (x : V) :
    lower x ≤ visits k x + (2 - (k : ℚ)/10000000) := by
  induction k generalizing x with
  | zero => simpa [visits] using (global_bounds x).2.1
  | succ k ih =>
    have hc : ((k+1 : ℕ) : ℚ) ≤ 20000000 := by exact_mod_cast hk
    by_cases h : lower x = 0
    · rw [h]
      linarith [visits_nonneg (k+1) x]
    · have ha := avg_mono (ih (by omega)) x
      rw [avg_add_const] at ha
      have hl := (global_bounds x).2.2.1 h
      rw [visits_next]
      push_cast
      linarith

private lemma green_interval (x : V) : (lower x : ℝ) ≤ G 4 x ∧ G 4 x ≤ (upper x : ℝ) := by
  let p (k : ℕ) := (prob k x : ℝ)
  have hG : G 4 x = ∑' k, p k := by norm_num [G, p, prob]
  have hpos (k : ℕ) : 0 ≤ p k := by dsimp [p, prob]; positivity
  have hv (k : ℕ) : (visits k x : ℝ) = ∑ j ∈ range k, p j := by
    simp [visits, p]
  have hs (k : ℕ) : ∑ j ∈ range k, p j ≤ (upper x : ℝ) := by
    rw [← hv]
    exact_mod_cast upper_visits k x
  have hsum := summable_of_sum_range_le hpos hs
  have hl := lower_visits 20000000 (by decide) x
  norm_num at hl
  rw [hG]
  constructor
  · refine le_trans ?_ (hsum.sum_le_tsum (range 20000000) (fun i _ => hpos i))
    rw [← hv]
    exact Rat.cast_le.mpr hl
  · exact hsum.tsum_le_of_sum_range_le hs

private def axis (m : ℤ) : V := ![m,0,0,0]

private lemma axis_bounds :
    0 < G 4 (axis 4) ∧ 4 * G 4 (axis 4) < G 4 (axis 2) := by
  have h2 := (green_interval (axis 2)).1
  have h4 := green_interval (axis 4)
  have e1 : lower (axis 4) = 9355381/1000000000 := by decide +kernel
  have e2 : lower (axis 2) = 61425267/1000000000 := by decide +kernel
  have e3 : upper (axis 4) = 14556382/1000000000 := by decide +kernel
  rw [e2] at h2
  rw [e1, e3] at h4
  norm_num at h2 h4
  constructor <;> linarith [h4.1, h4.2]

private lemma axis_dist (x y : V) (hne : x ≠ y) :
    d 4 x y = (Real.sqrt (G 4 (x-y)))⁻¹ := by
  have hn : 0 ≤ G 4 (x-y) := by unfold G; exact tsum_nonneg (fun k => by positivity)
  rw [d, if_neg hne, show (1:ℝ)/(2-(4:ℕ)) = -(1/2) by norm_num,
    Real.rpow_neg hn, ← Real.sqrt_eq_rpow]

private lemma axis_failure : d 4 (axis 4) 0 >
    d 4 (axis 4) (axis 2) + d 4 (axis 2) 0 := by
  have h42 : axis 4 ≠ axis 2 := by decide
  have h40 : axis 4 ≠ 0 := by decide
  have h20 : axis 2 ≠ 0 := by decide
  have he : axis 4 - axis 2 = axis 2 := by decide
  simp only [axis_dist _ _ h42, axis_dist _ _ h40, axis_dist _ _ h20, sub_zero, he]
  obtain ⟨hp,hr⟩ := axis_bounds
  have hu : 0 < Real.sqrt (G 4 (axis 4)) := Real.sqrt_pos.2 hp
  have hq : 0 < G 4 (axis 2) := by linarith
  have hv := Real.sqrt_pos.2 hq
  have hlt : 2*Real.sqrt (G 4 (axis 4)) < Real.sqrt (G 4 (axis 2)) := by
    apply (sq_lt_sq₀ (by positivity) hv.le).1
    nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
  field_simp
  linarith

private theorem triangle_false : ¬ (∀ n : ℕ, 3 ≤ n → ∀ x y z : Fin n → ℤ,
    d n x z ≤ d n x y + d n y z) := by
  intro h
  exact (not_le_of_gt axis_failure) (h 4 (by decide) (axis 4) (axis 2) 0)

end LatticeFour

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456293.main) := by
  intro h
  exact LatticeFour.triangle_false (fun n hn x y z => (h n hn).2.2 x y z)
