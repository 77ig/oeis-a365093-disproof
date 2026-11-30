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
  exact Nat.div_lt_self (by omega) (by omega)

/-- Auxiliary bound `padicVal p n < n` for `p ≥ 2` and `n ≥ 1`, used for termination of `A365092`. -/
public theorem padicVal_lt (p n : Nat) (hp : 2 ≤ p) (hn : 1 ≤ n) : padicVal p n < n := by
  unfold padicVal
  split
  next h =>
    have hdiv : n % p = 0 := by
      have := h.2.2
      simpa using this
    have hle : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdiv)
    have hq1 : 1 ≤ n / p := Nat.div_pos hle (by omega)
    have hqlt : n / p < n := Nat.div_lt_self (by omega) (by omega)
    have ih := padicVal_lt p (n / p) hp hq1
    omega
  next =>
    omega
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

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
  · have hp2 : 2 ≤ p := by
      have h1 : isPrime p = true := by
        cases h' : isPrime p <;> simp [h'] at _h
        rfl
      unfold isPrime at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1.1
    omega
  · have hp2 : 2 ≤ p := by
      have h1 : isPrime p = true := by
        cases h' : isPrime p <;> simp [h'] at _h
        rfl
      unfold isPrime at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1.1
    exact padicVal_lt p (n + 2) hp2 (by omega)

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

/-- Disproof of the OEIS A365093 submultiplicativity conjecture. -/
public theorem a365093_submultiplicative_disproof :
    ¬ (∀ m n : Nat, 2 ≤ m → 2 ≤ n → a365093 (m + n) ≤ a365093 m * a365093 n) := by
  sorry
