# oeis-a403226

Lean 4 formalization by Shubham Milind Phal and Gemini (Google DeepMind) resolving the asymptotic conjecture of Vladeta Jovovic for [OEIS sequence A403226](https://oeis.org/A403226) (the number `a(n)` of integer partitions of `2 * n` whose sum of distinct positive part multiplicities equals `n`), together with the complete stabilization and asymptotic phase diagram of the two-parameter linear family `a_{c, b}(n) = |{p |- c * n + b : R(p) = n}|` over all `c : Nat` and `b : Int`.

## Main results

- **Resolution of OEIS Conjecture A403226** (`oeis_a403226`, `OeisA403226.lean#L7978`): proves unconditionally that `a(n) ~ C * exp(pi * sqrt(2 * n / 3)) / n^(5/4)` as `n -> infinity`, where `C = sqrt(pi) * exp(3 * (1 - gamma) / 2) / (4 * 2^(1/4) * 3^(3/4))` and `gamma` is the Euler-Mascheroni constant.
- **Reduced-weight decomposition and critical stabilization** (`a403226_reduced_weight_decomposition`, `OeisA403226.lean#L4453`; `linear_regime_subcritical_and_critical`, `OeisA403226.lean#L4467`): establishes `a(n) + e(n) = atilde(n)` with all-`n` bounds `atilde(n) <= (n + 1) * exp(pi * sqrt(2 * n / 3))` and `e(n) <= 4 * (n + 1)^2 * exp((2 * pi / 3) * sqrt(n))`, vanishing for `c = 0` (`n > b`) and `(c = 1, b < 0)`, exact stabilization `a_{1, b}(n) = atilde(b)` for `b >= 0` and `n > 2 * b`, global constancy `a_{1, 0}(n) = 1`, and the sharp boundary identity `a_{1, b}(2 * b) + 1 = atilde(b)` for every `b >= 1`.
- **Elementary Hardy-Ramanujan asymptotic** (`hardy_ramanujan_partition_asymptotic`, `OeisA403226.lean#L4988`): proves `p(n) <= exp(pi * sqrt(2 * n / 3))` for all `n >= 0` and `p(n) ~ exp(pi * sqrt(2 * n / 3)) / (4 * n * sqrt(3))` without modular forms or Tauberian theorems.
- **Dual Euler-Mascheroni saddle limit and reduced-core asymptotic** (`dual_euler_mascheroni_saddle_limit`, `OeisA403226.lean#L5316`; `reducedCoreCount_asymptotic`, `OeisA403226.lean#L7764`): at `eps_n = pi / sqrt(6 * n)` and cutoff `M_n = floor(eps_n^(-3/4))`, proves `U(n) + log(eps_n * M_n) -> 1 - gamma`, `L(n) - log(sqrt(eps_n) * M_n) -> (1 - gamma) / 2`, `U(n) + L(n) + (1/2) * log(eps_n) -> 3 * (1 - gamma) / 2`, and `atilde(n) ~ C * exp(pi * sqrt(2 * n / 3)) / n^(5/4)` via negative-association concentration, conditional Bernoulli smoothing, and lattice Fourier inversion.
- **Supercritical linear regime and relative density** (`linear_regime_supercritical_asymptotic`, `OeisA403226.lean#L8051`): for every `c >= 2` and `b : Int`, proves the exact two-defect identity `a_{c, b}(n) + e^-_{c, b}(n) = atilde((c - 1) * n + b) + e^+_{c, b}(n)`, the `b`-invariant asymptotic `a_{c, b}(n) ~ (C / (c - 1)^(5/4)) * exp(pi * sqrt(2 * (c - 1) * n / 3)) / n^(5/4)`, and `a_{c, b}(n) / p((c - 1) * n) * (6 * (c - 1) * n)^(1/4) -> sqrt(pi) * exp(3 * (1 - gamma) / 2)`.

## Repository layout

- `OeisA403226.lean` -- complete self-contained formalization (`0` `sorry`, `0` custom axioms, `3` Mathlib imports, `19` exported definitions, `7` exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- theorem-statement interface and configuration for independent kernel verification with `comparator`.
- `paper/oeis_a403226.tex`, `paper/oeis_a403226.pdf` -- companion AMS paper with full proofs and line-number index.
- `formalization.yaml` -- Palomar `v0.4` formalization metadata and declaration alignment.
- `docbuild/` -- documentation build configuration (`doc-gen4`).

## Build and verification

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

All exported theorems depend only on the standard Lean 4 axioms `propext`, `Classical.choice`, and `Quot.sound`.

## License and registry

Licensed under Apache-2.0 (`LICENSE`). Metadata conforms to the Palomar registry specification (`https://submit.palomar-registry.org/`).
