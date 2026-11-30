/-
SPDX-License-Identifier: MIT
-/
module

public import Init

/-!
# OEIS A365093 Submultiplicativity Conjecture (Disproof)

`A365092 n` recursively replaces each prime factor `p` in the canonical prime
factorization of `n` by `(p - 1) + 1`, recursively factorizing `p - 1` (for `p > 2`)
and each exponent `e > 1`, counting the total number of `1`s used (with
`A365092 0 = A365092 1 = 0`).

`a365093 n` is the smallest positive integer `k` such that `A365092 k = n`
(or `0` if no such `k` exists).

The conjecture asks whether `a365093 (m + n) ≤ a365093 m * a365093 n` for all
`m, n ≥ 2`. This is false at `m = 14, n = 14`, where `a365093 14 = 47`,
`47 * 47 = 2209`, and `a365093 28 = 2447`.
-/

/-- Decidable primality test: `p ≥ 2` and no integer `2 ≤ d < p` divides `p`. -/
@[expose] public def isPrime (p : Nat) : Bool :=
  p ≥ 2 && (List.range p).all (fun d => d < 2 || p % d != 0)

/-- The `p`-adic valuation `v_p(n)`: the largest `e` such that `p ^ e ∣ n` (for `p ≥ 2, n ≥ 1`). -/
@[expose] public def padicVal (p n : Nat) : Nat :=
  if h : p ≥ 2 ∧ n ≥ 1 ∧ n % p == 0 then
    1 + padicVal p (n / p)
  else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 h.1

/-- Auxiliary bound `padicVal p n < n` for `p ≥ 2` and `n ≥ 1`, used for termination of `A365092`. -/
public theorem padicVal_lt (p n : Nat) (hp : 2 ≤ p) (hn : 1 ≤ n) : padicVal p n < n :=
  Nat.strongRecOn (motive := fun k => 1 ≤ k → padicVal p k < k) n
    (fun k ih hk =>
      (padicVal.eq_def p k).symm ▸
        dite (p ≥ 2 ∧ k ≥ 1 ∧ (k % p == 0) = true)
          (fun h =>
            have hdiv : k % p = 0 := beq_iff_eq.mp h.2.2
            have hle : p ≤ k := Nat.le_of_dvd hk (Nat.dvd_of_mod_eq_zero hdiv)
            have hp0 : 0 < p := Nat.lt_trans (Nat.succ_pos 0) hp
            have hq1 : 1 ≤ k / p := Nat.div_pos hle hp0
            have hqlt : k / p < k := Nat.div_lt_self hk hp
            have hrec : padicVal p (k / p) < k / p := ih (k / p) hqlt hq1
            have hadd : 1 + padicVal p (k / p) ≤ k / p := Nat.add_comm (padicVal p (k / p)) 1 ▸ hrec
            have hlt : 1 + padicVal p (k / p) < k := Nat.lt_of_le_of_lt hadd hqlt
            (dif_pos h).symm ▸ hlt)
          (fun h =>
            (dif_neg h).symm ▸ hk))
    hn

/-- Sum of a bounded-domain function `f p` over `0 ≤ p ≤ k`. -/
@[expose] public def sumUpTo : (k : Nat) → ((p : Nat) → p ≤ k → Nat) → Nat
  | 0, f => f 0 (Nat.le_refl 0)
  | k + 1, f =>
    sumUpTo k (fun p hp => f p (Nat.le_succ_of_le hp)) + f (k + 1) (Nat.le_refl (k + 1))

/-- OEIS A365092: sum over prime factors `p` of `n` of
`(if p = 2 then 2 else 1 + A365092 (p - 1)) + A365092 (v_p(n))`. -/
@[expose] public def A365092 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    sumUpTo (n + 2) fun p _hp =>
      if _h : isPrime p && (n + 2) % p == 0 then
        (if p = 2 then 2 else 1 + A365092 (p - 1)) + A365092 (padicVal p (n + 2))
      else 0
termination_by n => n
decreasing_by
  · exact Nat.lt_of_lt_of_le
      (Nat.sub_lt (Nat.lt_trans (Nat.succ_pos 0)
        (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp _h).1).1))
        (Nat.succ_pos 0)) _hp
  · exact padicVal_lt p (n + 2)
      (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp _h).1).1)
      (Nat.succ_pos (n + 1))

/-- Well-ordering descent finding the least natural number satisfying `P` below a witness `n`. -/
@[expose] public noncomputable def natInfGo (P : Nat → Prop) (n : Nat) (hn : P n) :
    { m : Nat // P m ∧ ∀ j < m, ¬ P j } :=
  open Classical in
  if hlt : ∃ j, j < n ∧ P j then
    natInfGo P (Classical.choose hlt) (Classical.choose_spec hlt).2
  else
    ⟨n, hn, fun j hj hPj => hlt ⟨j, hj, hPj⟩⟩
termination_by n
decreasing_by exact (Classical.choose_spec hlt).1

/-- Least natural number satisfying `P`, or `0` if none exists (matches `sInf` on `Nat`). -/
@[expose] public noncomputable def natInf (P : Nat → Prop) : Nat :=
  open Classical in
  if h : ∃ k, P k then
    (natInfGo P (Classical.choose h) (Classical.choose_spec h)).1
  else 0

/-- OEIS A365093: the smallest positive integer `k` such that `A365092 k = n`. -/
@[expose] public noncomputable def a365093 (n : Nat) : Nat :=
  natInf (fun k => 1 ≤ k ∧ A365092 k = n)

/-! ### Private Proof Implementation -/

private def IsPrimeP (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬ d ∣ p

private theorem isPrime_iff (p : Nat) : isPrime p = true ↔ IsPrimeP p := by
  unfold isPrime IsPrimeP
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨hp2, hall⟩
    refine ⟨hp2, fun d hd2 hdp hdvd => ?_⟩
    have h := hall d hdp
    rcases h with hlt | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨hp2, hall⟩
    refine ⟨hp2, fun d hdp => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · exact Or.inr (fun hmod => hall d (by omega) hdp (Nat.dvd_of_mod_eq_zero hmod))

private theorem IsPrimeP.two : IsPrimeP 2 :=
  ⟨Nat.le_refl 2, fun d hd2 hdp => by omega⟩

private theorem IsPrimeP.dvd_iff {p d : Nat} (hp : IsPrimeP p) (hd : d ∣ p) :
    d = 1 ∨ d = p := by
  have hle : d ≤ p := Nat.le_of_dvd (by have := hp.1; omega) hd
  by_cases hd0 : d = 0
  · subst hd0
    rcases hd with ⟨k, hk⟩
    have := hp.1; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdp : d = p
      · exact Or.inr hdp
      · exact False.elim (hp.2 d (by omega) (by omega) hd)

private theorem IsPrimeP.coprime_of_not_dvd {p a : Nat} (hp : IsPrimeP p) (hna : ¬ p ∣ a) :
    Nat.Coprime p a := by
  unfold Nat.Coprime
  have hgd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.dvd_iff hgd with h1 | hp'
  · exact h1
  · exfalso
    have hga : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
    rw [hp'] at hga
    exact hna hga

private theorem IsPrimeP.dvd_mul {p a b : Nat} (hp : IsPrimeP p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · exact Or.inr ((hp.coprime_of_not_dvd hpa).dvd_of_dvd_mul_left hd)

private theorem IsPrimeP.dvd_pow {p q e : Nat} (hp : IsPrimeP p) (hd : p ∣ q ^ e) :
    p ∣ q := by
  induction e with
  | zero =>
    rw [Nat.pow_zero] at hd
    have hle := Nat.le_of_dvd (by omega) hd
    have := hp.1
    omega
  | succ e ih =>
    rw [Nat.pow_succ] at hd
    rcases hp.dvd_mul hd with h1 | h2
    · exact ih h1
    · exact h2

private theorem padicVal_eq_zero_of_not_dvd {p n : Nat} (hnd : ¬ p ∣ n) : padicVal p n = 0 := by
  unfold padicVal
  split
  next h =>
    have hmod : n % p = 0 := by simpa using h.2.2
    exact False.elim (hnd (Nat.dvd_of_mod_eq_zero hmod))
  next => rfl

private theorem padicVal_succ_of_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n) (hd : p ∣ n) :
    padicVal p n = 1 + padicVal p (n / p) := by
  rw [padicVal]
  have hmod : n % p = 0 := Nat.mod_eq_zero_of_dvd hd
  have hcond : p ≥ 2 ∧ n ≥ 1 ∧ (n % p == 0) = true := ⟨hp, hn, by simpa using hmod⟩
  split
  · rfl
  · contradiction

private theorem padicVal_pow_self {p e : Nat} (hp : 2 ≤ p) : padicVal p (p ^ e) = e := by
  induction e with
  | zero =>
    rw [Nat.pow_zero]
    apply padicVal_eq_zero_of_not_dvd
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  | succ e ih =>
    have hpos : 1 ≤ p ^ (e + 1) := Nat.one_le_pow (e + 1) p (by omega)
    have hd : p ∣ p ^ (e + 1) := ⟨p ^ e, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rw [padicVal_succ_of_dvd hp hpos hd, Nat.pow_succ, Nat.mul_div_cancel _ (by omega), ih]
    omega

private theorem padicVal_mul_of_not_dvd {p x y : Nat} (hp : IsPrimeP p) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hny : ¬ p ∣ y) : padicVal p (x * y) = padicVal p x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have hp2 : 2 ≤ p := hp.1
    by_cases hpx : p ∣ x
    · have hpxy : p ∣ x * y := Nat.dvd_mul_right_of_dvd hpx y
      have hxy : 1 ≤ x * y := Nat.mul_le_mul hx hy
      rw [padicVal_succ_of_dvd hp2 hxy hpxy, padicVal_succ_of_dvd hp2 hx hpx]
      have hdiv : x * y / p = (x / p) * y := (Nat.div_mul_right_comm hpx y).symm
      rw [hdiv]
      have hle : p ≤ x := Nat.le_of_dvd (by omega) hpx
      have hq1 : 1 ≤ x / p := Nat.div_pos hle (by omega)
      have hqlt : x / p < x := Nat.div_lt_self (by omega) (by omega)
      rw [ih (x / p) hqlt hq1]
    · have hnpxy : ¬ p ∣ x * y := fun h =>
        (hp.dvd_mul h).elim hpx hny
      rw [padicVal_eq_zero_of_not_dvd hnpxy, padicVal_eq_zero_of_not_dvd hpx]

private def sumRange : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | k + 1, f => sumRange k f + f (k + 1)

private theorem sumUpTo_eq_sumRange (k : Nat) (f : Nat → Nat) :
    sumUpTo k (fun p _ => f p) = sumRange k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo, sumRange, ih]

private theorem sumRange_add (k : Nat) (f g : Nat → Nat) :
    sumRange k (fun p => f p + g p) = sumRange k f + sumRange k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_congr (k : Nat) (f g : Nat → Nat) (h : ∀ p, p ≤ k → f p = g p) :
    sumRange k f = sumRange k g := by
  induction k with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun p hp => h p (Nat.le_succ_of_le hp)), h (k + 1) (Nat.le_refl (k + 1))]

private theorem sumRange_zero (k : Nat) (f : Nat → Nat) (h : ∀ p, p ≤ k → f p = 0) :
    sumRange k f = 0 := by
  induction k with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun p hp => h p (Nat.le_succ_of_le hp)), h (k + 1) (Nat.le_refl (k + 1))]

private theorem sumRange_eq_of_zero_above (k m : Nat) (f : Nat → Nat) (hkm : k ≤ m)
    (hz : ∀ p, k < p → p ≤ m → f p = 0) : sumRange m f = sumRange k f := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    by_cases heq : k = m + 1
    · subst heq; rfl
    · have hle : k ≤ m := by omega
      simp only [sumRange]
      rw [hz (m + 1) (by omega) (Nat.le_refl _), Nat.add_zero]
      exact ih hle (fun p hp1 hp2 => hz p hp1 (Nat.le_succ_of_le hp2))

private theorem sumRange_single (m p : Nat) (f : Nat → Nat) (hpm : p ≤ m)
    (hz : ∀ q, q ≤ m → q ≠ p → f q = 0) : sumRange m f = f p := by
  induction m with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0; rfl
  | succ m ih =>
    simp only [sumRange]
    by_cases heq : p = m + 1
    · subst heq
      have hzero : sumRange m f = 0 :=
        sumRange_zero m f (fun q hq => hz q (by omega) (by omega))
      rw [hzero, Nat.zero_add]
    · rw [hz (m + 1) (Nat.le_refl _) (Ne.symm heq), Nat.add_zero]
      exact ih (by omega) (fun q hq hne => hz q (Nat.le_succ_of_le hq) hne)

private def termA (n p : Nat) : Nat :=
  if isPrime p && n % p == 0 then
    (if p = 2 then 2 else 1 + A365092 (p - 1)) + A365092 (padicVal p n)
  else 0

private theorem A365092_eq_sumRange (n : Nat) (hn : 2 ≤ n) :
    A365092 n = sumRange n (termA n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [A365092]
  exact sumUpTo_eq_sumRange (m + 2) (termA (m + 2))

private theorem termA_eq_zero_of_gt {n p : Nat} (hn : 1 ≤ n) (hgt : n < p) :
    termA n p = 0 := by
  unfold termA
  have hmod : n % p = n := Nat.mod_eq_of_lt hgt
  have hne : (n % p == 0) = false := by
    rw [hmod]
    simp only [beq_eq_false_iff_ne]
    omega
  rw [hne, Bool.and_false]
  rfl

private theorem A365092_prime_pow {p e : Nat} (hp : IsPrimeP p) (he : 1 ≤ e) :
    A365092 (p ^ e) = (if p = 2 then 2 else 1 + A365092 (p - 1)) + A365092 e := by
  have hp2 : 2 ≤ p := hp.1
  have hpe2 : 2 ≤ p ^ e := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (Nat.pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have hple : p ≤ p ^ e := by
    calc p = p ^ 1 := (Nat.pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  rw [A365092_eq_sumRange (p ^ e) hpe2]
  rw [sumRange_single (p ^ e) p (termA (p ^ e)) hple]
  · unfold termA
    have hpr : isPrime p = true := (isPrime_iff p).mpr hp
    have hdvd : p ∣ p ^ e := by
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      exact ⟨p ^ e', by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have hmod : (p ^ e % p == 0) = true := by
      simp [Nat.mod_eq_zero_of_dvd hdvd]
    simp only [hpr, hmod, Bool.and_true, ↓reduceIte, padicVal_pow_self hp2]
  · intro q _ hqp
    unfold termA
    by_cases hqpr : isPrime q = true
    · have hqP : IsPrimeP q := (isPrime_iff q).mp hqpr
      have hnd : ¬ q ∣ p ^ e := by
        intro hd
        have hqp_dvd : q ∣ p := hqP.dvd_pow hd
        rcases hp.dvd_iff hqp_dvd with h1 | h2
        · have := hqP.1; omega
        · exact hqp h2
      have hmod : (p ^ e % q == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h0
        exact hnd (Nat.dvd_of_mod_eq_zero h0)
      rw [hqpr, hmod, Bool.and_false]
      rfl
    · have hqf : isPrime q = false := by
        cases h' : isPrime q
        · rfl
        · exact absurd h' hqpr
      rw [hqf, Bool.false_and]
      rfl

private theorem A365092_mul_coprime {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : Nat.Coprime x y) :
    A365092 (x * y) = A365092 x + A365092 y := by
  by_cases hx1 : x = 1
  · subst hx1
    simp [A365092]
  by_cases hy1 : y = 1
  · subst hy1
    simp [A365092]
  have hx2 : 2 ≤ x := by omega
  have hy2 : 2 ≤ y := by omega
  have hxy2 : 2 ≤ x * y := by
    calc 2 ≤ 2 * 2 := by omega
      _ ≤ x * y := Nat.mul_le_mul hx2 hy2
  have hxle : x ≤ x * y := Nat.le_mul_of_pos_right x (by omega)
  have hyle : y ≤ x * y := Nat.le_mul_of_pos_left y (by omega)
  rw [A365092_eq_sumRange (x * y) hxy2, A365092_eq_sumRange x hx2, A365092_eq_sumRange y hy2]
  rw [← sumRange_eq_of_zero_above x (x * y) (termA x) hxle (fun p hp _ => termA_eq_zero_of_gt hx hp)]
  rw [← sumRange_eq_of_zero_above y (x * y) (termA y) hyle (fun p hp _ => termA_eq_zero_of_gt hy hp)]
  rw [← sumRange_add]
  apply sumRange_congr
  intro p _
  unfold termA
  by_cases hpr : isPrime p = true
  · have hpP : IsPrimeP p := (isPrime_iff p).mp hpr
    have hnotboth : ¬ (p ∣ x ∧ p ∣ y) := by
      rintro ⟨hpx, hpy⟩
      have hgd : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx hpy
      rw [hcop.gcd_eq_one] at hgd
      have := Nat.le_of_dvd (by omega) hgd
      have := hpP.1
      omega
    by_cases hpx : p ∣ x
    · have hnpy : ¬ p ∣ y := fun hpy => hnotboth ⟨hpx, hpy⟩
      have hpxy : p ∣ x * y := Nat.dvd_mul_right_of_dvd hpx y
      have mx : (x % p == 0) = true := by simp [Nat.mod_eq_zero_of_dvd hpx]
      have mxy : (x * y % p == 0) = true := by simp [Nat.mod_eq_zero_of_dvd hpxy]
      have my : (y % p == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h0; exact hnpy (Nat.dvd_of_mod_eq_zero h0)
      simp only [hpr, mx, mxy, my, Bool.and_true, Bool.and_false, ↓reduceIte,
        Bool.false_eq_true, padicVal_mul_of_not_dvd hpP hx hy hnpy, Nat.add_zero]
    · by_cases hpy : p ∣ y
      · have hpxy : p ∣ x * y := Nat.dvd_mul_left_of_dvd hpy x
        have my : (y % p == 0) = true := by simp [Nat.mod_eq_zero_of_dvd hpy]
        have mxy : (x * y % p == 0) = true := by simp [Nat.mod_eq_zero_of_dvd hpxy]
        have mx : (x % p == 0) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h0; exact hpx (Nat.dvd_of_mod_eq_zero h0)
        simp only [hpr, mx, mxy, my, Bool.and_true, Bool.and_false, ↓reduceIte,
          Bool.false_eq_true, Nat.zero_add]
        rw [Nat.mul_comm x y, padicVal_mul_of_not_dvd hpP hy hx hpx]
      · have hnpxy : ¬ p ∣ x * y := fun h => (hpP.dvd_mul h).elim hpx hpy
        have mx : (x % p == 0) = false := by
          simp only [beq_eq_false_iff_ne]; intro h0; exact hpx (Nat.dvd_of_mod_eq_zero h0)
        have my : (y % p == 0) = false := by
          simp only [beq_eq_false_iff_ne]; intro h0; exact hpy (Nat.dvd_of_mod_eq_zero h0)
        have mxy : (x * y % p == 0) = false := by
          simp only [beq_eq_false_iff_ne]; intro h0; exact hnpxy (Nat.dvd_of_mod_eq_zero h0)
        rw [hpr, mx, my, mxy, Bool.and_false]
        rfl
  · have hpf : isPrime p = false := by
      cases h' : isPrime p
      · rfl
      · exact absurd h' hpr
    rw [hpf, Bool.false_and]
    rfl

private def findOddDivFuel : Nat → Nat → Nat → Nat
  | 0, n, _ => n
  | fuel + 1, n, d =>
    if d * d > n then n
    else if n % d == 0 then d
    else findOddDivFuel fuel n (d + 2)

private theorem prime_of_no_small_div (n d : Nat) (hn : 2 ≤ n) (hgt : n < d * d)
    (hmin : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) : IsPrimeP n := by
  refine ⟨hn, fun k hk2 hkn hdvd => ?_⟩
  by_cases hkd : k < d
  · exact hmin k hk2 hkd hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq; omega
      · by_cases hq1 : q = 1
        · rw [hq1, Nat.mul_one] at hq; omega
        · omega
    have hqd : q < d := by
      by_cases hlt : q < d
      · exact hlt
      · have hdk : d ≤ k := by omega
        have hdq : d ≤ q := by omega
        have hmul : d * d ≤ k * q := Nat.mul_le_mul hdk hdq
        omega
    exact hmin q hq2 hqd ⟨k, by rw [Nat.mul_comm]; exact hq⟩

private theorem findOddDivFuel_spec (fuel n d : Nat) (hn : 2 ≤ n) (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (hfuel : n ≤ d + 2 * fuel) (hmin : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) :
    IsPrimeP (findOddDivFuel fuel n d) ∧ findOddDivFuel fuel n d ∣ n := by
  induction fuel generalizing d with
  | zero =>
    rw [findOddDivFuel]
    have hgt : n < d * d := by
      have hdd : 2 * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
      omega
    exact ⟨prime_of_no_small_div n d hn hgt hmin, Nat.dvd_refl n⟩
  | succ fuel ih =>
    rw [findOddDivFuel]
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte]
      exact ⟨prime_of_no_small_div n d hn hgt hmin, Nat.dvd_refl n⟩
    · simp only [hgt, ↓reduceIte]
      by_cases hdiv : n % d = 0
      · have hbeq : (n % d == 0) = true := by simpa using hdiv
        simp only [hbeq, ↓reduceIte]
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hdiv
        refine ⟨⟨by omega, fun k hk2 hkd hkdiv => hmin k hk2 hkd (Nat.dvd_trans hkdiv hdvd)⟩, hdvd⟩
      · have hbeq : (n % d == 0) = false := by
          simp only [beq_eq_false_iff_ne]; exact hdiv
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        apply ih (d + 2) (by omega) (by omega) (by omega)
        intro k hk2 hklt hdvd
        by_cases hlt : k < d
        · exact hmin k hk2 hlt hdvd
        · by_cases heq : k = d
          · subst heq
            exact hdiv (Nat.mod_eq_zero_of_dvd hdvd)
          · have hk1 : k = d + 1 := by omega
            have h2k : 2 ∣ k := ⟨(d + 1) / 2, by omega⟩
            exact hmin 2 (Nat.le_refl 2) (by omega) (Nat.dvd_trans h2k hdvd)

private def smallestPrimeFactor (n : Nat) : Nat :=
  if n % 2 == 0 then 2
  else findOddDivFuel n n 3

private theorem smallestPrimeFactor_spec (n : Nat) (hn : 2 ≤ n) :
    IsPrimeP (smallestPrimeFactor n) ∧ smallestPrimeFactor n ∣ n := by
  unfold smallestPrimeFactor
  by_cases h2 : n % 2 = 0
  · have hbeq : (n % 2 == 0) = true := by simpa using h2
    simp only [hbeq, ↓reduceIte]
    exact ⟨IsPrimeP.two, Nat.dvd_of_mod_eq_zero h2⟩
  · have hbeq : (n % 2 == 0) = false := by
      simp only [beq_eq_false_iff_ne]; exact h2
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    apply findOddDivFuel_spec n n 3 hn (Nat.le_refl 3) rfl (by omega)
    intro k hk2 hk3 hdvd
    have hk : k = 2 := by omega
    subst hk
    exact h2 (Nat.mod_eq_zero_of_dvd hdvd)

private def stripFactorFuel : Nat → Nat → Nat → Nat × Nat
  | 0, _, n => (0, n)
  | fuel + 1, p, n =>
    if n % p == 0 then
      let res := stripFactorFuel fuel p (n / p)
      (res.1 + 1, res.2)
    else (0, n)

private theorem stripFactorFuel_spec (fuel p n : Nat) (hp : 2 ≤ p) (hn : 1 ≤ n) (hfuel : n ≤ fuel) :
    p ^ (stripFactorFuel fuel p n).1 * (stripFactorFuel fuel p n).2 = n ∧
    1 ≤ (stripFactorFuel fuel p n).2 ∧
    ¬ p ∣ (stripFactorFuel fuel p n).2 := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    rw [stripFactorFuel]
    by_cases hdiv : n % p = 0
    · have hbeq : (n % p == 0) = true := by simpa using hdiv
      simp only [hbeq, ↓reduceIte]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hdiv
      have hle : p ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hq_pos : 1 ≤ n / p := Nat.div_pos hle (by omega)
      have hq_lt : n / p < n := Nat.div_lt_self (by omega) (by omega)
      have hih := ih (n / p) hq_pos (by omega)
      refine ⟨?_, hih.2.1, hih.2.2⟩
      calc p ^ ((stripFactorFuel fuel p (n / p)).1 + 1) * (stripFactorFuel fuel p (n / p)).2
          = p * (p ^ (stripFactorFuel fuel p (n / p)).1 * (stripFactorFuel fuel p (n / p)).2) := by
              rw [Nat.pow_succ, Nat.mul_comm _ p, Nat.mul_assoc]
        _ = p * (n / p) := by rw [hih.1]
        _ = n := Nat.mul_div_cancel' hdvd
    · have hbeq : (n % p == 0) = false := by
        simp only [beq_eq_false_iff_ne]; exact hdiv
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp, hn, fun hdvd => hdiv (Nat.mod_eq_zero_of_dvd hdvd)⟩

private def fastA365092Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n ≤ 1 then 0
    else
      let p := smallestPrimeFactor n
      let er := stripFactorFuel n p n
      (if p == 2 then 2 else 1 + fastA365092Fuel fuel (p - 1)) +
        fastA365092Fuel fuel er.1 + fastA365092Fuel fuel er.2

private def fastA365092 (n : Nat) : Nat :=
  fastA365092Fuel n n

private theorem fastA365092Fuel_eq (fuel n : Nat) (hfuel : n ≤ fuel) :
    fastA365092Fuel fuel n = A365092 n := by
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    simp [fastA365092Fuel, A365092]
  | succ fuel ih =>
    rw [fastA365092Fuel]
    by_cases hn1 : n ≤ 1
    · simp only [hn1, ↓reduceIte]
      rcases n with _ | _ | m
      · simp [A365092]
      · simp [A365092]
      · omega
    · simp only [hn1, ↓reduceIte]
      have hn2 : 2 ≤ n := by omega
      let p := smallestPrimeFactor n
      let er := stripFactorFuel n p n
      have hsp : IsPrimeP p ∧ p ∣ n := smallestPrimeFactor_spec n hn2
      have hsf : p ^ er.1 * er.2 = n ∧ 1 ≤ er.2 ∧ ¬ p ∣ er.2 :=
        stripFactorFuel_spec n p n hsp.1.1 (by omega) (Nat.le_refl n)
      have he1 : 1 ≤ er.1 := by
        by_cases h1 : 1 ≤ er.1
        · exact h1
        · exfalso
          have he0 : er.1 = 0 := by omega
          have hreq := hsf.1
          rw [he0, Nat.pow_zero, Nat.one_mul] at hreq
          rw [hreq] at hsf
          exact hsf.2.2 hsp.2
      have hple : p ≤ n := Nat.le_of_dvd (by omega) hsp.2
      have hp1 : p - 1 ≤ fuel := by have := hsp.1.1; omega
      have he_le : er.1 ≤ fuel := by
        have hpow : 2 ^ er.1 ≤ n := by
          calc 2 ^ er.1 ≤ p ^ er.1 := Nat.pow_le_pow_left hsp.1.1 _
            _ ≤ p ^ er.1 * er.2 := Nat.le_mul_of_pos_right _ hsf.2.1
            _ = n := hsf.1
        have := Nat.lt_two_pow_self (n := er.1)
        omega
      have hr_le : er.2 ≤ fuel := by
        have h2p : 2 ≤ p ^ er.1 := by
          calc 2 ≤ p := hsp.1.1
            _ = p ^ 1 := (Nat.pow_one _).symm
            _ ≤ p ^ er.1 := Nat.pow_le_pow_right (by have := hsp.1.1; omega) he1
        have hmul : 2 * er.2 ≤ n := by
          calc 2 * er.2 ≤ p ^ er.1 * er.2 := Nat.mul_le_mul_right _ h2p
            _ = n := hsf.1
        have := hsf.2.1
        omega
      have hcop : Nat.Coprime (p ^ er.1) er.2 :=
        (hsp.1.coprime_of_not_dvd hsf.2.2).pow_left er.1
      have hpe_pos : 1 ≤ p ^ er.1 := Nat.one_le_pow _ _ (by have := hsp.1.1; omega)
      have hA : A365092 n =
          (if p = 2 then 2 else 1 + A365092 (p - 1)) + A365092 er.1 + A365092 er.2 := by
        rw [← hsf.1, A365092_mul_coprime hpe_pos hsf.2.1 hcop, A365092_prime_pow hsp.1 he1]
      change ((if (p == 2) = true then 2 else 1 + fastA365092Fuel fuel (p - 1)) +
        fastA365092Fuel fuel er.1 + fastA365092Fuel fuel er.2) = A365092 n
      rw [hA, ih (p - 1) hp1, ih er.1 he_le, ih er.2 hr_le]
      by_cases hp2 : p = 2
      · simp [hp2]
      · have hb : (p == 2) = false := by simp only [beq_eq_false_iff_ne]; exact hp2
        simp [hp2, hb]

private theorem fastA365092_eq (n : Nat) : fastA365092 n = A365092 n :=
  fastA365092Fuel_eq n n (Nat.le_refl n)

private theorem natInf_spec {P : Nat → Prop} (h : ∃ k, P k) :
    P (natInf P) ∧ ∀ j < natInf P, ¬ P j := by
  unfold natInf
  simp only [h, ↓reduceDIte]
  exact (natInfGo P (Classical.choose h) (Classical.choose_spec h)).2

private theorem natInf_le {P : Nat → Prop} {k : Nat} (hk : P k) : natInf P ≤ k := by
  have hspec := natInf_spec ⟨k, hk⟩
  by_cases hlt : k < natInf P
  · exact False.elim (hspec.2 k hlt hk)
  · omega

private theorem le_natInf {P : Nat → Prop} {b : Nat} (hne : ∃ k, P k) (h : ∀ k, P k → b ≤ k) :
    b ≤ natInf P :=
  h (natInf P) (natInf_spec hne).1

private def checkRange : Nat → Nat → Nat → Bool
  | 0, lo, hi => lo > hi || (lo == hi && fastA365092 lo != 28)
  | depth + 1, lo, hi =>
    if lo > hi then true
    else if lo == hi then fastA365092 lo != 28
    else
      let mid := (lo + hi) / 2
      checkRange depth lo mid && checkRange depth (mid + 1) hi

private theorem checkRange_sound (depth lo hi : Nat) (h : checkRange depth lo hi = true) :
    ∀ k, lo ≤ k → k ≤ hi → fastA365092 k ≠ 28 := by
  induction depth generalizing lo hi with
  | zero =>
    rw [checkRange] at h
    intro k hk1 hk2
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
    rcases h with hgt | ⟨heq, hne⟩
    · omega
    · have hk : k = lo := by omega
      subst hk
      exact hne
  | succ depth ih =>
    rw [checkRange] at h
    intro k hk1 hk2
    have hnotgt : ¬ (lo > hi) := by omega
    simp only [hnotgt, ↓reduceIte] at h
    by_cases heq : lo = hi
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, bne_iff_ne] at h
      have hk : k = lo := by omega
      subst hk
      exact h
    · have hbeq : (lo == hi) = false := by simp only [beq_eq_false_iff_ne]; exact heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      let mid := (lo + hi) / 2
      by_cases hkm : k ≤ mid
      · exact ih lo mid h.1 k hk1 hkm
      · exact ih (mid + 1) hi h.2 k (by omega) hk2

private theorem check_47 : fastA365092 47 = 14 := by decide

private theorem check_2447 : fastA365092 2447 = 28 := by decide

private theorem check_range_1 : checkRange 10 1 550 = true := by decide
private theorem check_range_2 : checkRange 10 551 1100 = true := by decide
private theorem check_range_3 : checkRange 10 1101 1650 = true := by decide
private theorem check_range_4 : checkRange 10 1651 2209 = true := by decide

/-- Disproof of the OEIS A365093 submultiplicativity conjecture. -/
public theorem a365093_submultiplicative_disproof :
    ¬ (∀ m n : Nat, 2 ≤ m → 2 ≤ n → a365093 (m + n) ≤ a365093 m * a365093 n) := by
  intro hmain
  have h47 : A365092 47 = 14 := by rw [← fastA365092_eq]; exact check_47
  have h2447 : A365092 2447 = 28 := by rw [← fastA365092_eq]; exact check_2447
  have ha14 : a365093 14 ≤ 47 := natInf_le ⟨by omega, h47⟩
  have ha28 : 2210 ≤ a365093 28 := by
    apply le_natInf ⟨2447, by omega, h2447⟩
    rintro k ⟨hk1, hk28⟩
    by_cases hlt : k ≤ 2209
    · exfalso
      have hfk : fastA365092 k = 28 := by rw [fastA365092_eq]; exact hk28
      by_cases c1 : k ≤ 550
      · exact checkRange_sound 10 1 550 check_range_1 k hk1 c1 hfk
      · by_cases c2 : k ≤ 1100
        · exact checkRange_sound 10 551 1100 check_range_2 k (by omega) c2 hfk
        · by_cases c3 : k ≤ 1650
          · exact checkRange_sound 10 1101 1650 check_range_3 k (by omega) c3 hfk
          · exact checkRange_sound 10 1651 2209 check_range_4 k (by omega) hlt hfk
    · omega
  have h14 := hmain 14 14 (by omega) (by omega)
  rw [show 14 + 14 = 28 from rfl] at h14
  have hmul : a365093 14 * a365093 14 ≤ 47 * 47 := Nat.mul_le_mul ha14 ha14
  omega
