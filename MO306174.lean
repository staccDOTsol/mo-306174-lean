/-
  MO306174.lean - Standalone zero-import Lean 4.37.1 companion formalization
  for MathOverflow 306174 (google-deepmind/formal-conjectures#12772):
  "Are 5^2+2 = 3^3 and 5^3+3 = 2^7 the only solutions of x^n + n = y^m, and
   are 2^5-5 = 3^3 and 2^7-7 = 11^2 the only solutions of x^n - n = y^m,
   in integers x, n, y, m >= 2?"

  Author: @staccoverflow (https://x.com/staccoverflow)
  License: MIT

  Zero imports (no Mathlib, no Std), zero sorry, zero native_decide.
  Compiles cleanly with:
    elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO306174.lean

  Scope (honest):
  - All 4 known solutions (0 axioms, matching FC#12772):
    * `solution_plus_one`: 5^2 + 2 = 3^3
    * `solution_plus_two`: 5^3 + 3 = 2^7
    * `solution_minus_one`: 2^5 = 3^3 + 5
    * `solution_minus_two`: 2^7 = 11^2 + 7
  - Unconditional all-parameter structural exclusions (for ALL x, n, y, m >= 2):
    * `pow_succ_gap`: (a + 1)^n >= a^n + n * a^(n - 1) + 1 for all a >= 1, n >= 2.
    * `no_equal_exp_plus`: x^n + n != y^n for ALL x, y, n >= 2.
    * `no_equal_exp_minus`: x^n != y^n + n for ALL x, y, n >= 2.
    * `no_same_base_plus`: x^n + n != x^m for ALL x, n, m >= 2.
    * `no_same_base_minus`: x^n != x^m + n for ALL x, n, m >= 2.
    * `pow_mod_four_ne_two`: y^m % 4 != 2 for ALL y : Nat and ALL m >= 2.
    * `no_even_plus_mod_four`: if x is even and n % 4 = 2 (n >= 2), then
      x^n + n != y^m for ALL y, m >= 2.
    * `no_even_minus_mod_four`: if x is even and n % 4 = 2 (n >= 2), then
      x^n != y^m + n for ALL y, m >= 2.
  - The full conjectures remain open.
-/

namespace Mathoverflow306174

theorem solution_plus_one : 5 ^ 2 + 2 = 3 ^ 3 := by decide
theorem solution_plus_two : 5 ^ 3 + 3 = 2 ^ 7 := by decide
theorem solution_minus_one : 2 ^ 5 = 3 ^ 3 + 5 := by decide
theorem solution_minus_two : 2 ^ 7 = 11 ^ 2 + 7 := by decide

/-- Core Bernoulli-type strict gap: for all `a >= 1` and `n >= 2`,
    `a^n + n * a^(n - 1) + 1 <= (a + 1)^n`. -/
theorem pow_succ_gap (a n : Nat) (ha : 1 ≤ a) (hn : 2 ≤ n) :
    a ^ n + n * a ^ (n - 1) + 1 ≤ (a + 1) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero =>
    simp only [show 2 - 1 = 1 from rfl, Nat.pow_one]
    grind
  | succ k ih =>
    have hpow : (a + 1) ^ (k + 1 + 2) = (a + 1) ^ (k + 2) * (a + 1) := by
      rw [Nat.pow_succ]
    rw [hpow]
    have hih := ih (by omega)
    have hmul : (a ^ (k + 2) + (k + 2) * a ^ (k + 2 - 1) + 1) * (a + 1) ≤
        (a + 1) ^ (k + 2) * (a + 1) := Nat.mul_le_mul_right (a + 1) hih
    have hsub1 : k + 2 - 1 = k + 1 := by omega
    have hsub2 : k + 1 + 2 - 1 = k + 2 := by omega
    have hpow_a : a ^ (k + 1 + 2) = a ^ (k + 2) * a := by rw [Nat.pow_succ]
    have hpow_k : a ^ (k + 2) = a ^ (k + 1) * a := by rw [Nat.pow_succ]
    rw [hsub1] at hmul
    rw [hsub2, hpow_a]
    have hge1 : 1 ≤ a ^ (k + 1) := Nat.one_le_pow (k + 1) a ha
    have hmul_pos : 1 ≤ (k + 2) * a ^ (k + 1) := Nat.mul_pos (by omega) hge1
    have hge_a : 1 ≤ a := ha
    have hexpand :
        (a ^ (k + 2) + (k + 2) * a ^ (k + 1) + 1) * (a + 1) =
        a ^ (k + 2) * a + (k + 1 + 2) * a ^ (k + 2) + (k + 2) * a ^ (k + 1) + a + 1 := by
      rw [hpow_k]; grind
    rw [hexpand] at hmul
    omega

/-- Helper: `n < 2^n` for all `n`. -/
theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega

/-- For ALL `x, y, n >= 2`, `x^n + n != y^n`. -/
theorem no_equal_exp_plus (x y n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n) :
    x ^ n + n ≠ y ^ n := by
  intro heq
  have hx_lt_y : x < y := by
    match Nat.lt_or_ge x y with
    | .inl h => exact h
    | .inr hge =>
      have : y ^ n ≤ x ^ n := Nat.pow_le_pow_left hge n
      omega
  have hy_ge : x + 1 ≤ y := by omega
  have h1 : (x + 1) ^ n ≤ y ^ n := Nat.pow_le_pow_left hy_ge n
  have h2 : x ^ n + n * x ^ (n - 1) + 1 ≤ (x + 1) ^ n := pow_succ_gap x n (by omega) hn
  have hxp : 1 ≤ x ^ (n - 1) := Nat.one_le_pow (n - 1) x (by omega)
  have hnx : n ≤ n * x ^ (n - 1) := by
    have := Nat.mul_le_mul_left n hxp; simpa using this
  omega

/-- For ALL `x, y, n >= 2`, `x^n != y^n + n`. -/
theorem no_equal_exp_minus (x y n : Nat) (hy : 2 ≤ y) (hn : 2 ≤ n) :
    x ^ n ≠ y ^ n + n := by
  intro heq
  exact no_equal_exp_plus y x n hy hn heq.symm

/-- For ALL `x, n, m >= 2`, `x^n + n != x^m`. -/
theorem no_same_base_plus (x n m : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n) :
    x ^ n + n ≠ x ^ m := by
  intro heq
  have hn_lt_m : n < m := by
    match Nat.lt_or_ge n m with
    | .inl h => exact h
    | .inr hge =>
      have : x ^ m ≤ x ^ n := Nat.pow_le_pow_right (by omega) hge
      omega
  have h1 : x ^ (n + 1) ≤ x ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : x ^ n * 2 ≤ x ^ n * x := Nat.mul_le_mul_left (x ^ n) hx
  have hpow : x ^ (n + 1) = x ^ n * x := by rw [Nat.pow_succ]
  have hlt : n < x ^ n := Nat.lt_of_lt_of_le (lt_two_pow n) (Nat.pow_le_pow_left hx n)
  omega

/-- For ALL `x, n, m >= 2`, `x^n != x^m + n`. -/
theorem no_same_base_minus (x n m : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    x ^ n ≠ x ^ m + n := by
  intro heq
  have hm_lt_n : m < n := by
    match Nat.lt_or_ge m n with
    | .inl h => exact h
    | .inr hge =>
      have : x ^ n ≤ x ^ m := Nat.pow_le_pow_right (by omega) hge
      omega
  have hn3 : 3 ≤ n := by omega
  have h1 : x ^ m ≤ x ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : x ^ n = x ^ (n - 1) * x := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.pow_succ]
  have h2 : x ^ (n - 1) * 2 ≤ x ^ (n - 1) * x := Nat.mul_le_mul_left (x ^ (n - 1)) hx
  have hlt : n < x ^ (n - 1) := by
    have h2p : ∀ k : Nat, k + 3 < 2 ^ (k + 2) := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Nat.pow_succ]
        omega
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hsub : k + 3 - 1 = k + 2 := by omega
    rw [hsub]
    exact Nat.lt_of_lt_of_le (h2p k) (Nat.pow_le_pow_left hx (k + 2))
  omega

/-- For ALL `y : Nat` and ALL `m >= 2`, `y^m % 4 != 2`. -/
theorem pow_mod_four_ne_two (y m : Nat) (hm : 2 ≤ m) : y ^ m % 4 ≠ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hsq : y ^ (k + 2) = y ^ k * (y * y) := by
    rw [Nat.pow_add, Nat.pow_two]
  rw [hsq, Nat.mul_mod]
  by_cases hev : y % 2 = 0
  · have h4 : (y * y) % 4 = 0 := by
      have hy : y = 2 * (y / 2) := by omega
      rw [hy]
      have : 2 * (y / 2) * (2 * (y / 2)) = 4 * ((y / 2) * (y / 2)) := by grind
      rw [this]; omega
    rw [h4]; omega
  · have hodd_pow : ∀ j : Nat, y ^ j % 2 = 1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.pow_succ, Nat.mul_mod, ih]
        have : y % 2 = 1 := by omega
        rw [this]
    have h1 := hodd_pow k
    have h2 : (y * y) % 2 = 1 := by
      rw [Nat.mul_mod]
      have : y % 2 = 1 := by omega
      rw [this]
    have hprod_odd : (y ^ k % 4 * (y * y % 4)) % 4 % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), Nat.mul_mod]
      have h1' : y ^ k % 4 % 2 = 1 := by omega
      have h2' : y * y % 4 % 2 = 1 := by omega
      rw [h1', h2']
    omega

/-- Helper: if `x` is even and `n >= 2`, then `4 | x^n`. -/
private theorem four_dvd_pow_even {x n : Nat} (heven : x % 2 = 0) (hn : 2 ≤ n) :
    x ^ n % 4 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [Nat.pow_add, Nat.pow_two]
  have hx : x = 2 * (x / 2) := by omega
  rw [hx]
  have : 2 * (x / 2) * (2 * (x / 2)) = 4 * ((x / 2) * (x / 2)) := by grind
  rw [this, Nat.mul_mod]; simp

/-- Infinite family exclusion (plus): if `x` is even and `n % 4 = 2`,
    then `x^n + n != y^m` for ALL `y : Nat` and ALL `m >= 2`. -/
theorem no_even_plus_mod_four {x n y m : Nat}
    (heven : x % 2 = 0) (hn4 : n % 4 = 2) (hm : 2 ≤ m) :
    x ^ n + n ≠ y ^ m := by
  intro heq
  have hx4 : x ^ n % 4 = 0 := four_dvd_pow_even heven (by omega)
  have hmod : (x ^ n + n) % 4 = 2 := by rw [Nat.add_mod, hx4, hn4]
  rw [heq] at hmod
  exact pow_mod_four_ne_two y m hm hmod

/-- Infinite family exclusion (minus): if `x` is even and `n % 4 = 2`,
    then `x^n != y^m + n` for ALL `y : Nat` and ALL `m >= 2`. -/
theorem no_even_minus_mod_four {x n y m : Nat}
    (heven : x % 2 = 0) (hn4 : n % 4 = 2) (hm : 2 ≤ m) :
    x ^ n ≠ y ^ m + n := by
  intro heq
  have hx4 : x ^ n % 4 = 0 := four_dvd_pow_even heven (by omega)
  have hmod : y ^ m % 4 = 2 := by
    have h := congrArg (fun z => z % 4) heq
    rw [hx4] at h
    omega
  exact pow_mod_four_ne_two y m hm hmod

#print axioms solution_plus_one
#print axioms solution_plus_two
#print axioms solution_minus_one
#print axioms solution_minus_two
#print axioms pow_succ_gap
#print axioms no_equal_exp_plus
#print axioms no_equal_exp_minus
#print axioms no_same_base_plus
#print axioms no_same_base_minus
#print axioms pow_mod_four_ne_two
#print axioms no_even_plus_mod_four
#print axioms no_even_minus_mod_four

end Mathoverflow306174
