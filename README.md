> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# mo-306174-lean

Standalone zero-import Lean `4.37.1` companion formalization for MathOverflow 306174 (`google-deepmind/formal-conjectures#12772`: the Diophantine equations `x^n + n = y^m` and `x^n - n = y^m` for `x, n, y, m >= 2`).

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Verified Theorems (`namespace Mathoverflow306174`)

Zero imports, zero `sorry`, zero `native_decide`, zero `set_option`. Of the 12 headline theorems, 4 depend on **0 axioms** and 8 depend strictly on `[propext, Classical.choice, Quot.sound]`:

- Known solutions (**`0` axioms**):
  - `solution_plus_one`: `5^2 + 2 = 3^3`.
  - `solution_plus_two`: `5^3 + 3 = 2^7`.
  - `solution_minus_one`: `2^5 = 3^3 + 5`.
  - `solution_minus_two`: `2^7 = 11^2 + 7`.
- Unconditional all-parameter exclusions (std-3):
  - `pow_succ_gap`: `a^n + n * a^(n - 1) + 1 <= (a + 1)^n` for all `a >= 1, n >= 2`.
  - `no_equal_exp_plus` & `no_equal_exp_minus`: `x^n + n != y^n` and `x^n != y^n + n` for all `x, y, n >= 2`.
  - `no_same_base_plus` & `no_same_base_minus`: `x^n + n != x^m` and `x^n != x^m + n` for all `x, n, m >= 2`.
  - `pow_mod_four_ne_two`: `y^m % 4 != 2` for all `y : Nat` and all `m >= 2`.
  - `no_even_plus_mod_four` & `no_even_minus_mod_four`: if `x` is even and `n % 4 = 2`, then `x^n + n != y^m` and `x^n != y^m + n` for all `y, m >= 2`.

Note: `MO306174.lean` includes trailing `#print axioms` statements at lines 220-231 so running `lean` prints axiom usage directly.

## Contents

- `MO306174.lean` (`233` lines, `9,176` bytes, SHA256 `a6386f5461cbf0f9456df04990f72316a431a6d93dedf7ee7ee18bb1400cfd26`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO306174.lean
shasum -a 256 -c SHA256SUMS.txt
```

The full conjectures remain open.
