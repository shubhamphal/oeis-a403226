module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

set_option maxSynthPendingDepth 3

namespace OeisA403226

/-- Set of distinct positive part multiplicities occurring in an integer partition `p`. -/
def distinctMultSet {m : ℕ} (p : Nat.Partition m) : Finset ℕ :=
  p.parts.toFinset.image p.parts.count

/-- Sum of distinct positive part multiplicities of an integer partition `p`. -/
def distinctMultSum {m : ℕ} (p : Nat.Partition m) : ℕ :=
  (distinctMultSet p).sum id

/-- OEIS A403226: number of integer partitions of `2 * n` whose sum of distinct
multiplicities equals `n`. -/
def a403226 (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition (2 * n) => distinctMultSum p = n).card

/-- Classical partition function `p(n)`: number of integer partitions of `n`. -/
def partitionCount (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

/-- Reduced weight `m - distinctMultSum p` of an integer partition `p` of `m`. -/
def reducedWeight {m : ℕ} (p : Nat.Partition m) : ℕ :=
  m - distinctMultSum p

/-- Number of unit-free integer partitions (`1 notin p.parts`) of reduced weight `w`. -/
def reducedCoreCount (w : ℕ) : ℕ :=
  (Finset.range (2 * w + 1)).sum fun m =>
    (Finset.univ.filter fun p : Nat.Partition m =>
      1 ∉ p.parts ∧ reducedWeight p = w).card

/-- Collision defect for OEIS A403226: number of unit-free partitions of reduced weight `n`
for which `n - distinctMultSum p` already appears as a multiplicity of `p`. -/
def collisionDefect (n : ℕ) : ℕ :=
  (Finset.range (2 * n + 1)).sum fun m =>
    (Finset.univ.filter fun p : Nat.Partition m =>
      1 ∉ p.parts ∧ reducedWeight p = n ∧ n - distinctMultSum p ∈ distinctMultSet p).card

/-- Two-parameter linear family `a_{c, b}(n)`: number of integer partitions of `c * n + b`
whose sum of distinct multiplicities equals `n` (zero when `c * n + b < 0`). -/
def linearMultPartitionCount (c : ℕ) (b : ℤ) (n : ℕ) : ℕ :=
  if (c : ℤ) * (n : ℤ) + b < 0 then 0
  else (Finset.univ.filter fun p : Nat.Partition ((c : ℤ) * (n : ℤ) + b).toNat =>
    distinctMultSum p = n).card

/-- Forward collision defect `e^-_{c, b}(n)` in the linear-regime reduced-weight identity. -/
def forwardCollisionDefect (c : ℕ) (b : ℤ) (n : ℕ) : ℕ :=
  let N : ℕ := (((c - 1 : ℕ) : ℤ) * (n : ℤ) + b).toNat
  (Finset.range (2 * N + 1)).sum fun m =>
    (Finset.univ.filter fun p : Nat.Partition m =>
      1 ∉ p.parts ∧ reducedWeight p = N ∧
        (n < distinctMultSum p ∨ n - distinctMultSum p ∈ distinctMultSet p)).card

/-- Reverse collision defect `e^+_{c, b}(n)` in the linear-regime reduced-weight identity. -/
def reverseCollisionDefect (c : ℕ) (b : ℤ) (n : ℕ) : ℕ :=
  let M : ℕ := ((c : ℤ) * (n : ℤ) + b).toNat
  (Finset.range M).sum fun m =>
    (Finset.univ.filter fun p : Nat.Partition m =>
      1 ∉ p.parts ∧ distinctMultSum p = n ∧ M - m ∈ distinctMultSet p).card

/-- Classical Hardy-Ramanujan leading asymptotic `exp(pi * sqrt(2 * n / 3)) / (4 * n * sqrt(3))`. -/
noncomputable def hardyRamanujanAsymptotic (n : ℕ) : ℝ :=
  Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) / (4 * (n : ℝ) * Real.sqrt 3)

/-- Hardy-Ramanujan inverse-temperature saddle parameter `pi / sqrt(6 * n)`. -/
noncomputable def saddleScale (n : ℕ) : ℝ :=
  Real.pi / Real.sqrt (6 * (n : ℝ))

/-- Mesoscopic-to-macroscopic multiplicity cutoff `floor(saddleScale(n)^(-3/4))`. -/
noncomputable def cutoffMult (n : ℕ) : ℕ :=
  Nat.floor (saddleScale n ^ (-(3 / 4 : ℝ)))

/-- Decoupled single-part partition function `Z_{n, k}` separating multiplicities `m <= M_n`
(weight `k * m`) from multiplicities `m > M_n` (weight `(k - 1) * m`). -/
noncomputable def partPartitionFn (n k : ℕ) : ℝ :=
  let q : ℝ := Real.exp (-saddleScale n)
  let M : ℕ := cutoffMult n
  (1 - q ^ (k * (M + 1))) / (1 - q ^ k) +
    q ^ ((k - 1) * (M + 1)) / (1 - q ^ (k - 1))

/-- Macroscopic upper-tail log-ratio `sum_{k=2}^{n+1} log(Z_{n, k} * (1 - q_n^k))`. -/
noncomputable def upperTailLogFactor (n : ℕ) : ℝ :=
  (Finset.Icc 2 (n + 1)).sum fun k =>
    Real.log (partPartitionFn n k * (1 - Real.exp (-saddleScale n) ^ k))

/-- Scaled mesoscopic lower-tail mean multiplicity sum under the decoupled product law. -/
noncomputable def lowerTailScaledMean (n : ℕ) : ℝ :=
  let ε : ℝ := saddleScale n
  let q : ℝ := Real.exp (-ε)
  ε * (Finset.Icc 1 (cutoffMult n)).sum fun m =>
    (m : ℝ) * (1 - (Finset.Icc 2 (n + 1)).prod fun k =>
      1 - (partPartitionFn n k)⁻¹ * q ^ (k * m))

/-- Transcendental prefactor `sqrt(pi) * exp(3*(1 - gamma)/2) / (4 * 2^(1/4) * 3^(3/4))`
in Vladeta Jovovic's OEIS A403226 conjecture. -/
noncomputable def jovovicConstant : ℝ :=
  Real.sqrt Real.pi * Real.exp (3 * (1 - Real.eulerMascheroniConstant) / 2) /
    (4 * (2 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ))

/-- Leading asymptotic `C * exp(pi * sqrt(2 * n / 3)) / n^(5/4)` for OEIS A403226. -/
noncomputable def a403226Asymptotic (n : ℕ) : ℝ :=
  jovovicConstant * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) /
    (n : ℝ) ^ (5 / 4 : ℝ)

/-- Leading shift-invariant asymptotic `(C / (c - 1)^(5/4)) * exp(pi*sqrt(2*(c-1)*n/3)) / n^(5/4)`
for the supercritical linear family `a_{c, b}(n)` with `c >= 2`. -/
noncomputable def linearMultAsymptotic (c n : ℕ) : ℝ :=
  (jovovicConstant / ((c - 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) *
    Real.exp (Real.pi * Real.sqrt (2 * ((c - 1 : ℕ) : ℝ) * (n : ℝ) / 3)) /
    (n : ℝ) ^ (5 / 4 : ℝ)

/-- Exact reduced-weight unit-free decomposition `a(n) + e(n) = atilde(n)` and explicit bounds
`atilde(n) <= (n + 1) * exp(pi * sqrt(2*n/3))`, `e(n) <= 4 * (n + 1)^2 * exp(2*pi*sqrt(n)/3)`. -/
theorem a403226_reduced_weight_decomposition (n : ℕ) :
    collisionDefect n ≤ reducedCoreCount n ∧
      a403226 n + collisionDefect n = reducedCoreCount n ∧
      (reducedCoreCount n : ℝ) ≤
        ((n : ℝ) + 1) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) ∧
      (collisionDefect n : ℝ) ≤
        4 * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * Real.pi * Real.sqrt (n : ℝ) / 3) := by
  sorry

/-- Subcritical vanishing and sharp critical stabilization of the linear family `a_{c, b}(n)` for
`c <= 1`: eventual vanishing for `c = 0`, global vanishing for `c = 1` with `b < 0`, exact
stabilization `a_{1, b}(n) = atilde(b)` for all `b >= 0` and `n > 2 * b`, global constancy
`a_{1, 0}(n) = 1`, and exact sharp sub-stabilization `a_{1, b}(2 * b) + 1 = atilde(b)` for every
`b >= 1`. -/
theorem linear_regime_subcritical_and_critical :
    (∀ (b : ℤ) (n : ℕ), b < (n : ℤ) → linearMultPartitionCount 0 b n = 0) ∧
    (∀ (b : ℤ) (n : ℕ), b < 0 → linearMultPartitionCount 1 b n = 0) ∧
    (∀ (b n : ℕ), 2 * b < n → linearMultPartitionCount 1 (b : ℤ) n = reducedCoreCount b) ∧
    (∀ n : ℕ, linearMultPartitionCount 1 0 n = 1) ∧
    (∀ b : ℕ, 1 ≤ b → linearMultPartitionCount 1 (b : ℤ) (2 * b) + 1 = reducedCoreCount b) := by
  sorry

/-- Elementary, modular-form-free and Tauberian-free proof of the Hardy-Ramanujan partition
asymptotic `p(n) ~ exp(pi * sqrt(2 * n / 3)) / (4 * n * sqrt(3))`, together with the explicit
all-`n` upper bound `p(n) <= exp(pi * sqrt(2 * n / 3))`. -/
theorem hardy_ramanujan_partition_asymptotic :
    (∀ n : ℕ, (partitionCount n : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))) ∧
      Filter.Tendsto (fun n : ℕ => (partitionCount n : ℝ) / hardyRamanujanAsymptotic n)
        Filter.atTop (nhds 1) := by
  sorry

/-- Dual Euler-Mascheroni saddle decomposition and exact multiplicity-cutoff cancellation:
as `n -> infinity` with `eps_n = pi / sqrt(6*n)` and `M_n = floor(eps_n^(-3/4))`, the macroscopic
upper-tail log-ratio contributes `(1 - gamma) - log(eps_n * M_n)`, the mesoscopic lower-tail scaled
mean contributes `(1 - gamma)/2 + log(sqrt(eps_n) * M_n)`, and their sum cancels `log M_n` to yield
`3*(1 - gamma)/2 - (1/2)*log(eps_n)`. -/
theorem dual_euler_mascheroni_saddle_limit :
    Filter.Tendsto (fun n : ℕ =>
        upperTailLogFactor n + Real.log (saddleScale n * (cutoffMult n : ℝ)))
      Filter.atTop (nhds (1 - Real.eulerMascheroniConstant)) ∧
    Filter.Tendsto (fun n : ℕ =>
        lowerTailScaledMean n - Real.log (Real.sqrt (saddleScale n) * (cutoffMult n : ℝ)))
      Filter.atTop (nhds ((1 - Real.eulerMascheroniConstant) / 2)) ∧
    Filter.Tendsto (fun n : ℕ =>
        upperTailLogFactor n + lowerTailScaledMean n + (1 / 2 : ℝ) * Real.log (saddleScale n))
      Filter.atTop (nhds (3 * (1 - Real.eulerMascheroniConstant) / 2)) := by
  sorry

/-- Asymptotic formula for the reduced-weight unit-free partition count `atilde(n)`:
`atilde(n) ~ (sqrt(pi)*exp(3*(1 - gamma)/2) / (4 * 2^(1/4) * 3^(3/4))) * exp(pi*sqrt(2*n/3)) /
  n^(5/4)`
as `n -> infinity`, which by `linear_regime_subcritical_and_critical` also gives the `b -> infinity`
asymptotic of the stabilized critical values `lim_{n -> infinity} a_{1, b}(n) = atilde(b)`. -/
theorem reducedCoreCount_asymptotic :
    Filter.Tendsto (fun n : ℕ => (reducedCoreCount n : ℝ) / a403226Asymptotic n)
      Filter.atTop (nhds 1) := by
  sorry

/-- Resolution of Vladeta Jovovic's open conjecture for OEIS A403226:
the number `a(n)` of integer partitions of `2 * n` whose sum of distinct positive multiplicities
equals `n` satisfies
`a(n) ~ (sqrt(pi)*exp(3*(1 - gamma)/2) / (4 * 2^(1/4) * 3^(3/4))) * exp(pi*sqrt(2*n/3)) / n^(5/4)`
as `n -> infinity`, where `gamma` is the Euler-Mascheroni constant. -/
theorem oeis_a403226 :
    Filter.Tendsto (fun n : ℕ => (a403226 n : ℝ) / a403226Asymptotic n)
      Filter.atTop (nhds 1) := by
  sorry

/-- Supercritical exact decomposition, shift-invariant asymptotic law, and relative sub-partition
density for the two-parameter linear family `a_{c,
  b}(n)` across all integers `c >= 2` and `b : Int`. -/
theorem linear_regime_supercritical_asymptotic (c : ℕ) (hc : 2 ≤ c) (b : ℤ) :
    (∀ n : ℕ, 0 ≤ ((c - 1 : ℕ) : ℤ) * (n : ℤ) + b → 0 ≤ (c : ℤ) * (n : ℤ) + b →
      linearMultPartitionCount c b n + forwardCollisionDefect c b n =
        reducedCoreCount (((c - 1 : ℕ) : ℤ) * (n : ℤ) + b).toNat +
          reverseCollisionDefect c b n) ∧
    Filter.Tendsto (fun n : ℕ => (linearMultPartitionCount c b n : ℝ) / linearMultAsymptotic c n)
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n : ℕ =>
        (linearMultPartitionCount c b n : ℝ) / (partitionCount ((c - 1) * n) : ℝ) *
          (6 * ((c - 1 : ℕ) : ℝ) * (n : ℝ)) ^ (1 / 4 : ℝ))
      Filter.atTop
      (nhds (Real.sqrt Real.pi * Real.exp (3 * (1 - Real.eulerMascheroniConstant) / 2))) := by
  sorry

end OeisA403226

end
