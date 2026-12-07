module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.ZetaValues

/-!
# Asymptotic Enumeration of Integer Partitions by Sum of Distinct Multiplicities (OEIS A403226)

This module resolves the open asymptotic conjecture of Vladeta Jovovic for OEIS A403226,
enumerating integer partitions of `2 * n` whose sum of distinct positive multiplicities equals
`n`, and establishes the complete asymptotic and stabilization phase diagram of the two-parameter
linear family counting integer partitions of `c * n + b` with sum of distinct multiplicities `n`
for all `c : Nat` and `b : Int`, together with a self-contained elementary proof of the
Hardy-Ramanujan partition asymptotic without modular forms or Tauberian theorems.
-/

@[expose] public section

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

section
open Finset Filter Real intervalIntegral
private alias dW := mul_le_mul_of_nonneg_left
private alias dX := mul_le_mul_of_nonneg_right
private alias dY := le_trans
private alias dZ := mem_filter
private alias d0 := div_le_div_of_nonneg_right
private alias d1 := eventually_ge_atTop
private alias d2 := mem_Icc
private alias d3 := exp_pos
private alias d4 := pow_le_pow_left₀
private alias d5 := sum_congr
private alias d6 := abs_of_nonneg
private alias d7 := mul_nonneg
private alias d8 := mem_range
private alias d9 := exp_lt_one_iff
private alias ea := exp_nat_mul
private alias eb := squeeze_zero_norm'
private alias ec := Nat.cast_pos
private alias ed := mul_sum
private alias ee := sum_le_sum
private alias ef := Nat.cast_nonneg
private alias eg := add_one_le_exp
private alias eh := pow_le_pow_of_le_one
private alias ei := exp_le_exp
private alias ek := Multiset.mem_toFinset
private alias el := sum_add_distrib
private alias em := mul_le_mul
private alias en := tendsto_natCast_atTop_atTop
private alias eo := mul_le_of_le_one_right
private alias ep := Fintype.mem_piFinset
private alias er := integral_add_adjacent_intervals
private alias es := sum_nonneg
private alias et := hasDerivAt_id
private alias eu := sum_sub_distrib
private alias ev := Set.uIcc_of_le
private alias ew := sq_nonneg
private alias ex := pow_lt_one₀
private alias ey := norm_of_nonneg
private alias ez := mul_assoc
private alias eA := Nat.cast_le
private alias eB := pow_le_one₀
private alias eC := monotoneOn_of_deriv_nonneg
private alias eD := one_div_le_one_div_of_le
private alias eE := sub_nonneg
private alias eF := tendsto_pow_mul_exp_neg_atTop_nhds_zero
private alias eG := mem_attach
private alias eH := le_div_iff₀
private alias eI := div_le_div_iff₀
private alias eJ := mul_zero
private alias eK := sub_pos
private alias eL := pow_nonneg
private alias eM := add_le_add
private alias eN := Nat.lt_floor_add_one
private alias eO := mul_one
private alias eP := exp_add
private alias eQ := intervalIntegrable_const
private alias eR := abs_of_pos
private alias eS := Set.mem_Ici
private alias eT := sum_le_sum_of_subset_of_nonneg
private alias eU := one_le_rpow_of_pos_of_le_one_of_nonpos
private alias eV := two_pos
private alias eW := rpow_natCast
private alias eX := hasDerivAt_pow
private alias eY := one_mul
private alias eZ := rpow_add
private alias e4 := mul_le_of_le_one_left
private alias e5 := exp_le_one_iff
private alias e6 := add_zero
private alias e7 := abs_add_le
private alias e8 := Multiset.count_eq_zero
private alias e9 := mul_comm
private alias fa := le_mul_of_one_le_left
private alias fb := smul_eq_mul
private alias fc := rpow_le_rpow_of_exponent_ge
private alias fd := div_le_iff₀
private alias fe := Nat.zero_le
private alias ff := Eventually.of_forall
private alias fg := inv_eq_one_div
private alias fh := div_nonneg
private alias fi := nsmul_eq_mul
private alias fj := Nat.mul_le_mul_left
private alias fk := integral_mono_on
private alias fl := norm_eq_abs
private alias fm := exp_zero
private alias fo := tendsto_const_nhds
private alias fp := continuousOn_const
private alias fq := Multiset.count_pos
private alias fr := mul_pos
private alias fs := abs_mul
private alias ft := Real.hasDerivAt_exp
private alias fu := abs_nonneg
private alias fw := mem_singleton
private alias fx := sum_filter_add_sum_filter_not
private alias fy := sqrt_pos
private alias fz := Complex.norm_exp_ofReal_mul_I
private alias fA := Nat.floor_le
private alias fB := Nat.cast_one
private alias fC := rpow_mul
private alias fD := lt_of_lt_of_le
private alias fE := div_le_div₀
private alias fF := prod_congr
private alias fG := Nat.le_floor
private alias fH := sum_const
private alias fI := sum_eq_zero
private alias fJ := neg_add_cancel
private alias fK := abs_sum_le_sum_abs
private alias fL := Nat.add_sub_cancel
private alias fM := continuousOn_id
private alias fN := sqrt_eq_rpow
private alias fO := Nat.succ_pos
private alias fP := Nat.card_Icc
private alias fQ := div_le_div_of_nonneg_left
private alias fR := Complex.norm_real
private alias fS := add_sum_erase
private alias fT := sq_sqrt
private alias fU := pow_pos
private alias fV := integral_nonneg
private alias fW := integral_const_mul
private alias fX := prod_mul_distrib
private alias fY := sum_range_succ
private alias fZ := sqrt_le_sqrt
private alias f0 := pi_pos
private alias f3 := mul_pow
private alias f4 := integral_sub
private alias f5 := hasDerivAt_neg
private alias f6 := add_neg_cancel
private alias f7 := abs_sub_comm
private alias f8 := Nat.cast_sub
private alias f9 := Multiset.sum_replicate
private alias gb := tendsto_sub_nhds_zero_iff
private alias gc := Nat.sub_add_cancel
private alias gd := rpow_neg
private alias gf := prod_nonneg
private alias gg := pow_ne_zero
private alias gh := le_of_eq
private alias gi := integral_eq_sub_of_hasDerivAt
private alias gj := abs_le
private alias gk := inv_le_one_of_one_le₀
private alias gl := mem_insert
private alias gm := half_pos
private alias gn := rpow_le_rpow_of_nonpos
private alias go := mul_sub
private alias gp := mem_univ
private alias gq := antitoneOn_of_deriv_nonpos
private alias gr := sum_mul
private alias gs := pow_mul
private alias gu := mul_add
private alias gv := rpow_pos_of_pos
private alias gw := rpow_neg_one
private alias gx := exp_neg
private alias gy := abs_neg
private alias gz := Nat.cast_sum
private alias gA := mul_div_assoc
private alias gB := convex_Ici
private alias gC := abs_of_nonpos
private alias gD := Multiset.count_replicate
private alias gE := one_pos
private alias gG := div_pos
private alias gH := zero_add
private alias gI := norm_integral_le_integral_norm
private alias gJ := mul_nonpos_of_nonneg_of_nonpos
private alias gK := integral_congr
private alias gL := hasDerivAt_const
private alias gM := sqrt_nonneg
private alias gN := pow_one
private alias gO := interior_Ici
private alias gP := Nat.cast_mul
private alias gQ := sqrt_mul
private alias gR := norm_mul
private alias gS := single_le_sum
private alias gT := mem_image
private alias gU := rpow_nonneg
private alias gW := div_le_self
private alias gX := div_eq_mul_inv
private alias gY := sqrt_sq
private alias gZ := log_div
private theorem pLP {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) : s.prod f ≤ s.prod g := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih =>
    rw [prod_cons, prod_cons]; rw [forall_mem_cons] at h0 h1
    exact mul_le_mul h1.1 (ih h0.2 h1.2) (gf h0.2) (h0.1.trans h1.1)
private theorem gV {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : s.prod f ≤ 1 := (pLP h0 h1).trans (by simp)
private lemma aa {m : ℕ} (p : Nat.Partition m) (r : ℕ) :
    r ∈ distinctMultSet p ↔ 1 ≤ r ∧ ∃ k : ℕ, Multiset.count k p.parts = r := by
  simp only [distinctMultSet, gT, ek]; exact ⟨fun ⟨k, hk, h⟩ => ⟨h ▸ fq.mpr hk, k, h⟩,
    fun ⟨hr, k, h⟩ => ⟨k, fq.mp (h.symm ▸ hr), h⟩⟩
private lemma ab {m : ℕ} {p : Nat.Partition m} {r : ℕ} (hr : r ∈ distinctMultSet p) : 0 < r :=
  ((aa p r).mp hr).1
private lemma ad {m : ℕ} {p : Nat.Partition m} {r : ℕ} (hr : r ∈ distinctMultSet p) :
    r ≤ distinctMultSum p := single_le_sum (f := id) (fun _ _ => fe _) hr
private lemma ae (s : Multiset ℕ) (f : ℕ → ℕ) :
    (s.map f).sum = s.toFinset.sum fun k => Multiset.count k s * f k := by
  induction s using Multiset.induction_on with | empty => simp | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [insert_eq_of_mem ha, ← fS s.toFinset (fun k => Multiset.count k (a ::ₘ s) * f k) ha,
        ← fS s.toFinset (fun k => Multiset.count k s * f k) ha, Multiset.count_cons_self, d5 rfl
        fun k hk => congr_arg (· * f k) (Multiset.count_cons_of_ne (ne_of_mem_erase hk) s)]; ring
    · rw [sum_insert ha, Multiset.count_cons_self, e8.mpr (mt ek.mpr ha), d5 rfl fun k hk =>
          congr_arg (· * f k) (Multiset.count_cons_of_ne (fun h : k = a => ha (h ▸ hk)) s)]; ring
private lemma af (s : Multiset ℕ) : s.sum = s.toFinset.sum (fun k => Multiset.count k s * k) := by
  simpa using ae s id
private lemma ag (s : Multiset ℕ) {k : ℕ} (hk : 0 < k) :
    Multiset.count k s ≤ s.sum := by
  by_cases hm : k ∈ s.toFinset
  · rw [af]
    exact dY (Nat.le_mul_of_pos_right _ hk)
      (single_le_sum (f := fun j => Multiset.count j s * j) (fun _ _ => fe _) hm)
  · simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hm)]
private def ah {m : ℕ} (p : Nat.Partition m) (r : ℕ) : Finset ℕ :=
  p.parts.toFinset.filter fun k => Multiset.count k p.parts = r
private def ai {m : ℕ} (p : Nat.Partition m) (r : ℕ) : ℕ := (ah p r).sum id
private lemma aj {m : ℕ} {p : Nat.Partition m} (h1 : 1 ∉ p.parts)
    {k : ℕ} (hk : k ∈ p.parts) : 2 ≤ k := by
  have := p.parts_pos hk; have : k ≠ 1 := fun h => h1 (h ▸ hk); omega
private lemma ak {m : ℕ} {p : Nat.Partition m} {r : ℕ}
    (hr : r ∈ distinctMultSet p) : (ah p r).Nonempty := by
  rcases gT.mp hr with ⟨k, hk, rfl⟩; exact ⟨k, dZ.mpr ⟨hk, rfl⟩⟩
private lemma al {m : ℕ} {p : Nat.Partition m} {r : ℕ}
    (hr : r ∈ distinctMultSet p) : 1 ≤ ai p r := by
  rcases ak hr with ⟨k, hk⟩
  exact dY (p.parts_pos (ek.mp (dZ.mp hk).1)) (single_le_sum (f := id) (fun _ _ => fe _) hk)
private lemma am {m : ℕ} {p : Nat.Partition m}
    (h1 : 1 ∉ p.parts) {r : ℕ} (hr : r ∈ distinctMultSet p) : 2 ≤ ai p r := by
  rcases ak hr with ⟨k, hk⟩
  exact dY (aj h1 (ek.mp (dZ.mp hk).1)) (single_le_sum (f := id) (fun _ _ => fe _) hk)
private lemma ao {m : ℕ} {p : Nat.Partition m} (h1 : 1 ∉ p.parts)
    {r : ℕ} (hr : r ∈ distinctMultSet p) (hle : ai p r ≤ 4) :
    ah p r = {ai p r} := by
  rcases ak hr with ⟨k, hk⟩; have hmem : ∀ j ∈ ah p r, 2 ≤ j := fun j hj =>
    aj h1 (ek.mp (dZ.mp hj).1)
  have hsing : ah p r = {k} := by
    ext j
    refine ⟨fun hj => fw.mpr ?_, fun hj => (fw.mp hj) ▸ hk⟩
    by_contra hjk
    have hsp := fS (ah p r) id hk
    have hje := single_le_sum (f := id) (fun _ _ => fe _) (mem_erase.mpr ⟨hjk, hj⟩)
    have := hmem k hk; have := hmem j hj; change id k + _ = ai p r at hsp
    simp only [id] at hsp hje; omega
  have hs : ai p r = k := by simp [ai, hsing]
  rw [hs, hsing]
private lemma ap {m : ℕ} (p : Nat.Partition m) :
    m = (distinctMultSet p).sum fun r => r * ai p r := by
  refine p.parts_sum.symm.trans ?_
  rw [af, distinctMultSet, ← sum_fiberwise_of_maps_to (g := fun k => Multiset.count k p.parts)
      (fun _ hk => mem_image_of_mem _ hk)]
  refine d5 rfl fun r _ => ?_
  simp only [ai, ah, ed, id]; exact d5 rfl fun k hk => by rw [(dZ.mp hk).2]
private lemma aq {m : ℕ} (p : Nat.Partition m) :
    distinctMultSum p ≤ m := by
  conv_rhs => rw [ap p]
  exact ee fun r hr => by simpa using fj r (al hr)
private lemma ar {m : ℕ} {p : Nat.Partition m}
    (h1 : 1 ∉ p.parts) : 2 * distinctMultSum p ≤ m := by
  conv_rhs => rw [ap p]
  rw [distinctMultSum, ed]; refine ee fun r hr => ?_
  have := fj r (am h1 hr); simp only [id]; omega
private lemma au {m : ℕ} (p : Nat.Partition m) :
    reducedWeight p = (distinctMultSet p).sum fun r => r * (ai p r - 1) := by
  suffices h : (distinctMultSet p).sum (fun r => r * (ai p r - 1)) +
      distinctMultSum p = m by rw [reducedWeight]; omega
  conv_rhs => rw [ap p]
  rw [distinctMultSum, ← el]; refine d5 rfl fun r hr => ?_
  have h1 := al hr; simp only [id, ← Nat.mul_add_one, gc h1]
private lemma av {m : ℕ} {p : Nat.Partition m}
    (h1 : 1 ∉ p.parts) : distinctMultSum p ≤ reducedWeight p := by
  have := ar h1; rw [reducedWeight]; omega
private lemma aw {m : ℕ} {p : Nat.Partition m}
    (h1 : 1 ∉ p.parts) : m ≤ 2 * reducedWeight p := by
  have := ar h1; rw [reducedWeight]; omega
private lemma ax {m : ℕ} {p : Nat.Partition m}
    (h1 : 1 ∉ p.parts) (heq : distinctMultSum p = reducedWeight p) :
    p.parts = Multiset.replicate (reducedWeight p) 2 := by
  have hadd : (distinctMultSet p).sum (fun r => r * (ai p r - 2)) +
      distinctMultSum p = reducedWeight p := by
    rw [au p, distinctMultSum, ← el]; refine d5 rfl fun r hr => ?_
    have h2 := am h1 hr; have hs : ai p r - 2 + 1 = ai p r - 1 := by omega
    simp only [id, ← Nat.mul_add_one, hs]
  have hrep : p.parts = Multiset.replicate (Multiset.card p.parts) 2 := by
    refine Multiset.eq_replicate.mpr ⟨rfl, fun k hk => ?_⟩
    set r := Multiset.count k p.parts
    have hr : r ∈ distinctMultSet p := mem_image_of_mem _ (ek.mpr hk)
    have h0 : r * (ai p r - 2) = 0 := by
      have := single_le_sum (f := fun t => t * (ai p t - 2)) (fun _ _ => fe _) hr; omega
    have hrp := ab hr; have h2 := am h1 hr
    have hf2 : ai p r = 2 := by rcases Nat.mul_eq_zero.mp h0 with h | h <;> omega
    have hs := ao h1 hr (by omega)
    rw [hf2] at hs; exact fw.mp (hs ▸ dZ.mpr ⟨ek.mpr hk, rfl⟩)
  have hsum : m = 2 * Multiset.card p.parts := p.parts_sum.symm.trans (by
    conv_lhs => rw [hrep]
    rw [f9, fb, e9])
  have := aq p
  have hrw : reducedWeight p = Multiset.card p.parts := by rw [reducedWeight] at heq ⊢; omega
  rw [hrep, hrw]
private lemma ay {m : ℕ} {p : Nat.Partition m}
    (h1 : 1 ∉ p.parts) :
    p.parts.toFinset.sum (fun k => Multiset.count k p.parts * (k - 1)) ≤ reducedWeight p := by
  rw [au p, distinctMultSet, ← sum_fiberwise_of_maps_to (g := fun k => Multiset.count k p.parts)
      (fun _ hk => mem_image_of_mem _ hk)]
  refine ee fun r hr => ?_
  have hrew : (ah p r).sum (fun k => Multiset.count k p.parts * (k - 1)) =
      r * (ah p r).sum fun k => k - 1 := by
    rw [ed]; exact d5 rfl fun k hk => by rw [(dZ.mp hk).2]
  change (ah p r).sum _ ≤ _; rw [hrew]; refine fj r ?_
  have hc : 1 ≤ (ah p r).card := card_pos.mpr (ak hr)
  have hadd : (ah p r).sum (fun k => k - 1) + (ah p r).card =
      ai p r := by
    rw [ai, card_eq_sum_ones, ← el]; refine d5 rfl fun k hk => ?_
    have := aj h1 (ek.mp (dZ.mp hk).1); simp only [id]; omega
  omega
private lemma az {m : ℕ} {p : Nat.Partition m} (h1 : 1 ∉ p.parts) :
    p.parts.toFinset.sum (fun k => Multiset.count k p.parts * (2 * k - 3)) ≤
      2 * reducedWeight p - distinctMultSum p := by
  have hle := aq p; have h2le := av h1
  have hadd0 : (distinctMultSet p).sum (fun r => r * (2 * ai p r - 3)) +
      3 * distinctMultSum p = 2 * m := by
    conv_rhs => rw [ap p]
    rw [distinctMultSum, ed, ed, ← el]; refine d5 rfl fun r hr => ?_
    have h2 := am h1 hr; have hs : 2 * ai p r - 3 + 3 = 2 * ai p r := by omega
    simp only [id]
    calc r * (2 * ai p r - 3) + 3 * r
        = r * (2 * ai p r - 3 + 3) := by ring
      _ = 2 * (r * ai p r) := by rw [hs]; ring
  have hrhs : 2 * reducedWeight p - distinctMultSum p =
      (distinctMultSet p).sum fun r => r * (2 * ai p r - 3) := by
    rw [reducedWeight] at h2le ⊢; omega
  rw [hrhs, distinctMultSet, ← sum_fiberwise_of_maps_to (g := fun k => Multiset.count k p.parts)
    (fun _ hk => mem_image_of_mem _ hk)]
  refine ee fun r hr => ?_
  have hrew : (ah p r).sum (fun k => Multiset.count k p.parts * (2 * k - 3)) =
      r * (ah p r).sum fun k => 2 * k - 3 := by
    rw [ed]; exact d5 rfl fun k hk => by rw [(dZ.mp hk).2]
  change (ah p r).sum _ ≤ _; rw [hrew]; refine fj r ?_
  have hc : 1 ≤ (ah p r).card := card_pos.mpr (ak hr)
  have hadd : (ah p r).sum (fun k => 2 * k - 3) + 3 * (ah p r).card =
      2 * ai p r := by
    rw [ai, ed, e9 3, ← fb, ← fH, ← el]; refine d5 rfl fun k hk => ?_
    have := aj h1 (ek.mp (dZ.mp hk).1); simp only [id]; omega
  omega
private def aA {M : ℕ} (p : Nat.Partition M) :
    Nat.Partition (M - Multiset.count 1 p.parts) where
  parts := p.parts.filter fun k => k ≠ 1
  parts_pos hk := p.parts_pos (Multiset.mem_of_mem_filter hk)
  parts_sum := by
    have hsp := (Multiset.filter_add_not (fun k => k = 1) p.parts).symm
    have hone : p.parts.filter (fun k => k = 1) = Multiset.replicate (Multiset.count 1 p.parts) 1 :=
      (Multiset.filter_eq' p.parts 1)
    have hsum : M = Multiset.count 1 p.parts + (p.parts.filter fun k => k ≠ 1).sum :=
      p.parts_sum.symm.trans (by
        conv_lhs => rw [hsp]
        rw [Multiset.sum_add, hone, f9, fb, eO])
    omega
private lemma aB {M : ℕ} (p : Nat.Partition M) :
    1 ∉ (aA p).parts := by simp [aA]
private lemma aC {m1 m2 : ℕ} {p1 : Nat.Partition m1} {p2 : Nat.Partition m2}
    (h : p1.parts = p2.parts) :
    (⟨m1, p1⟩ : Σ m : ℕ, Nat.Partition m) = ⟨m2, p2⟩ := by
  have hm : m1 = m2 := p1.parts_sum.symm.trans (h.symm ▸ p2.parts_sum)
  cases hm; exact congr_arg (Sigma.mk m1) (Nat.Partition.ext h)
private lemma aD {M : ℕ} (p : Nat.Partition M) {k : ℕ} (hk : k ≠ 1) :
    Multiset.count k (aA p).parts = Multiset.count k p.parts := by
  rw [aA, Multiset.count_filter, if_pos hk]
private def aE {m : ℕ} (q : Nat.Partition m) (r M : ℕ) (hM : m + r = M) : Nat.Partition M where
  parts := Multiset.replicate r 1 + q.parts
  parts_pos hk := by
    rcases Multiset.mem_add.mp hk with h | h
    · exact (Multiset.eq_of_mem_replicate h) ▸ Nat.zero_lt_one
    · exact q.parts_pos h
  parts_sum := by
    rw [Multiset.sum_add, f9, fb, eO, q.parts_sum, add_comm, hM]
private lemma aF {m : ℕ} {q : Nat.Partition m} (h1 : 1 ∉ q.parts)
    (r M : ℕ) (hM : m + r = M) : Multiset.count 1 (aE q r M hM).parts = r := by
  simp [aE, Multiset.count_eq_zero.mpr h1]
private lemma aG {m : ℕ} {q : Nat.Partition m} (h1 : 1 ∉ q.parts)
    {r M : ℕ} (hr : 0 < r) (hM : m + r = M) :
    distinctMultSet (aE q r M hM) = insert r (distinctMultSet q) := by
  ext t; simp only [aa, gl]; constructor
  · rintro ⟨ht, k, hkc⟩
    by_cases hk : k = 1
    · subst hk; exact Or.inl (hkc.symm.trans (aF h1 r M hM))
    · refine Or.inr ⟨ht, k, ?_⟩
      simpa [aE, Multiset.count_replicate, if_neg (Ne.symm hk)] using hkc
  · rintro (rfl | ⟨ht, k, rfl⟩)
    · exact ⟨hr, 1, aF h1 t M hM⟩
    · have hk : k ≠ 1 := fun h => by simp [h, Multiset.count_eq_zero.mpr h1] at ht
      exact ⟨ht, k, by simp [aE, Multiset.count_replicate, if_neg (Ne.symm hk)]⟩
private lemma aH {m : ℕ} {q : Nat.Partition m} (h1 : 1 ∉ q.parts)
    {r M : ℕ} (hnot : r ∉ distinctMultSet q) (hM : m + r = M) :
    distinctMultSum (aE q r M hM) = distinctMultSum q + r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [distinctMultSum, distinctMultSet, aE]
  · rw [distinctMultSum, aG h1 hr hM, sum_insert hnot, distinctMultSum, id, add_comm]
private lemma aI {m : ℕ} {q : Nat.Partition m} (h1 : 1 ∉ q.parts)
    {r M : ℕ} (hmem : r ∈ distinctMultSet q) (hM : m + r = M) :
    distinctMultSum (aE q r M hM) = distinctMultSum q := by
  rw [distinctMultSum, aG h1 (ab hmem) hM, insert_eq_of_mem hmem, distinctMultSum]
private lemma aJ {M : ℕ} (p : Nat.Partition M) : Multiset.count 1 p.parts ≤ M :=
  dY (ag p.parts Nat.one_pos) p.parts_sum.le
private lemma aK {M : ℕ} (p : Nat.Partition M) :
    aE (aA p) (Multiset.count 1 p.parts) M
      (gc (aJ p)) = p := by
  ext1; ext k
  simp only [aE, aA, Multiset.count_add, gD, Multiset.count_filter]; by_cases hk : k = 1
  · subst hk; simp
  · rw [if_neg (Ne.symm hk), if_pos hk, gH]
private lemma aL {M : ℕ} {p1 p2 : Nat.Partition M}
    (h : (⟨M - Multiset.count 1 p1.parts, aA p1⟩ : Σ t : ℕ, Nat.Partition t) =
      ⟨M - Multiset.count 1 p2.parts, aA p2⟩) : p1 = p2 := by
  have hm : M - Multiset.count 1 p1.parts = M - Multiset.count 1 p2.parts := congr_arg Sigma.fst h
  have := aJ p1; have := aJ p2; ext1; ext k
  by_cases hk : k = 1
  · subst hk; omega
  · have hp := congr_arg (fun z : Σ t : ℕ, Nat.Partition t => z.2.parts) h
    rw [← aD p1 hk, ← aD p2 hk]; exact congr_arg _ hp
private lemma aM {m r M : ℕ} {q : Nat.Partition m} (h1 : 1 ∉ q.parts) (hM : m + r = M) :
    (⟨M - Multiset.count 1 (aE q r M hM).parts, aA (aE q r M hM)⟩ :
        Σ t : ℕ, Nat.Partition t) = ⟨m, q⟩ ∧
      distinctMultSet (aA (aE q r M hM)) = distinctMultSet q := by
  have hp : (aA (aE q r M hM)).parts = q.parts := by
    ext k
    by_cases hk : k = 1
    · subst hk; simp [aA, Multiset.count_eq_zero.mpr h1]
    · rw [aD _ hk]
      simp [aE, Multiset.count_replicate, if_neg (Ne.symm hk)]
  exact ⟨aC hp, by simp [distinctMultSet, hp]⟩
private lemma aN (M n : ℕ) (hMn : n ≤ M) :
    (Finset.univ.filter fun p : Nat.Partition M => distinctMultSum p = n).card +
      ((range (2 * (M - n) + 1)).sum fun m =>
        (Finset.univ.filter fun q : Nat.Partition m =>
          1 ∉ q.parts ∧ reducedWeight q = M - n ∧
            (n < distinctMultSum q ∨ n - distinctMultSum q ∈ distinctMultSet q)).card) =
      reducedCoreCount (M - n) + ((range M).sum fun m =>
          (Finset.univ.filter fun q : Nat.Partition m =>
            1 ∉ q.parts ∧ distinctMultSum q = n ∧ M - m ∈ distinctMultSet q).card) := by
  classical
  set N := M - n; set A := univ.filter fun p : Nat.Partition M => distinctMultSum p = n
  set A0 := A.filter fun p => Multiset.count 1 p.parts ∉ distinctMultSet (aA p)
  set A1 := A.filter fun p => Multiset.count 1 p.parts ∈ distinctMultSet (aA p)
  have hAp : A.card = A0.card + A1.card := by
    rw [add_comm, ← card_filter_add_card_filter_not
      (p := fun p : Nat.Partition M => Multiset.count 1 p.parts ∈ distinctMultSet (aA p))]
  set bad : ∀ {m}, Nat.Partition m → Prop := fun q =>
    n < distinctMultSum q ∨ n - distinctMultSum q ∈ distinctMultSet q
  set Cgood : Finset (Σ m : ℕ, Nat.Partition m) := (range (2 * N + 1)).sigma fun m =>
    univ.filter fun q : Nat.Partition m => 1 ∉ q.parts ∧ reducedWeight q = N ∧ ¬bad q
  set Eminus : Finset (Σ m : ℕ, Nat.Partition m) := (range (2 * N + 1)).sigma fun m =>
    univ.filter fun q : Nat.Partition m => 1 ∉ q.parts ∧ reducedWeight q = N ∧ bad q
  set Eplus : Finset (Σ m : ℕ, Nat.Partition m) := (range M).sigma fun m =>
    univ.filter fun q : Nat.Partition m =>
      1 ∉ q.parts ∧ distinctMultSum q = n ∧ M - m ∈ distinctMultSet q
  have hCsum : Cgood.card + Eminus.card = reducedCoreCount N := by
    simp only [Cgood, Eminus, card_sigma, reducedCoreCount, ← el]; refine d5 rfl fun m _ => ?_
    simp only [← and_assoc, ← filter_filter, add_comm]
    exact card_filter_add_card_filter_not fun q : Nat.Partition m => bad q
  have hA0 : A0.card = Cgood.card := by
    refine card_bij (fun p _ => ⟨M - Multiset.count 1 p.parts, aA p⟩) ?_ (fun _ _ _ _ => aL) ?_
    · intro p hp
      have hpA : distinctMultSum p = n := (dZ.mp (dZ.mp hp).1).2; have hnot := (dZ.mp hp).2
      have hle := aJ p; have hsum : distinctMultSum (aA p) + Multiset.count 1 p.parts = n := by
        have h := aH (aB p) hnot (gc hle); rwa [aK p, hpA, eq_comm] at h
      have hrw : reducedWeight (aA p) = M - n := by rw [reducedWeight]; omega
      have hmle := aw (aB p)
      have heq : n - distinctMultSum (aA p) = Multiset.count 1 p.parts := by omega
      have hmle2 : M - Multiset.count 1 p.parts ≤ 2 * (M - n) := hrw ▸ hmle
      have hRle : distinctMultSum (aA p) ≤ n := by omega
      refine mem_sigma.mpr ⟨d8.mpr (by dsimp only [N]; omega), dZ.mpr ⟨gp _, aB p, hrw,
          fun h => h.elim (fun hl => absurd hl (not_lt.mpr hRle)) fun hm => hnot ?_⟩⟩
      rwa [heq] at hm
    · rintro ⟨m, q⟩ hq
      rcases (dZ.mp (mem_sigma.mp hq).2).2 with ⟨h1, hrw, hnor⟩
      have hRle : distinctMultSum q ≤ n := not_lt.mp fun h => hnor (Or.inl h)
      have hnot : n - distinctMultSum q ∉ distinctMultSet q := fun h => hnor (Or.inr h)
      have hqm := aq q; have hmM : m + (n - distinctMultSum q) = M := by
        rw [reducedWeight] at hrw; dsimp only [N] at hrw; omega
      rcases aM h1 hmM with ⟨hsig, hdms⟩; have hc1 := aF h1 (n - distinctMultSum q) M hmM
      refine ⟨aE q (n - distinctMultSum q) M hmM, dZ.mpr ⟨dZ.mpr ⟨gp _, ?_⟩, ?_⟩, hsig⟩
      · rw [aH h1 hnot hmM, Nat.add_sub_of_le hRle]
      · rw [hdms, hc1]; exact hnot
  have hA1 : A1.card = Eplus.card := by
    refine card_bij (fun p _ => ⟨M - Multiset.count 1 p.parts, aA p⟩) ?_ (fun _ _ _ _ => aL) ?_
    · intro p hp
      have hpA : distinctMultSum p = n := (dZ.mp (dZ.mp hp).1).2; have hmem := (dZ.mp hp).2
      have hrp : 0 < Multiset.count 1 p.parts := ab hmem
      have hle : Multiset.count 1 p.parts ≤ M := aJ p; have hR : distinctMultSum (aA p) = n := by
        have h := aI (aB p) hmem (gc hle); rwa [aK p, hpA, eq_comm] at h
      have hlt : M - Multiset.count 1 p.parts < M := Nat.sub_lt (by omega) hrp
      have hsub : M - (M - Multiset.count 1 p.parts) = Multiset.count 1 p.parts := by omega
      exact mem_sigma.mpr ⟨d8.mpr hlt, dZ.mpr ⟨gp _, aB p, hR, by rwa [hsub]⟩⟩
    · rintro ⟨m, q⟩ hq
      have hmlt : m < M := d8.mp (mem_sigma.mp hq).1
      rcases (dZ.mp (mem_sigma.mp hq).2).2 with ⟨h1, hR, hmem⟩
      have hmM : m + (M - m) = M := by omega
      rcases aM h1 hmM with ⟨hsig, hdms⟩; have hc1 := aF h1 (M - m) M hmM
      refine ⟨aE q (M - m) M hmM, dZ.mpr ⟨dZ.mpr ⟨gp _, ?_⟩, ?_⟩, hsig⟩
      · rw [aI h1 hmem hmM, hR]
      · rw [hdms, hc1]; exact hmem
  have hEm : Eminus.card = _ := card_sigma _ _; have hEp : Eplus.card = _ := card_sigma _ _
  change A.card + _ = reducedCoreCount N + _; rw [← hEm, ← hEp, hAp, hA0, hA1, ← hCsum]; omega
private lemma aO (n : ℕ) :
    a403226 n + collisionDefect n = reducedCoreCount n := by
  have hgen := aN (2 * n) n (by omega)
  have h2n : 2 * n - n = n := by omega
  rw [h2n] at hgen
  have hEp : ((range (2 * n)).sum fun m => (univ.filter fun q : Nat.Partition m =>
      1 ∉ q.parts ∧ distinctMultSum q = n ∧ 2 * n - m ∈ distinctMultSet q).card) = 0 :=
    fI fun m hm => card_eq_zero.mpr <| filter_eq_empty_iff.mpr fun q _ ⟨h1, hR, _⟩ => by
      have := ar h1; have := d8.mp hm; omega
  have hEm : ((range (2 * n + 1)).sum fun m => (univ.filter fun q : Nat.Partition m =>
      1 ∉ q.parts ∧ reducedWeight q = n ∧
        (n < distinctMultSum q ∨ n - distinctMultSum q ∈ distinctMultSet q)).card) =
      collisionDefect n :=
    d5 rfl fun m _ => congr_arg card <| filter_congr fun q _ =>
      ⟨fun ⟨h1, hrw, h⟩ => ⟨h1, hrw, h.resolve_left (have := av h1; by omega)⟩,
       fun ⟨h1, hrw, hm⟩ => ⟨h1, hrw, Or.inr hm⟩⟩
  rw [hEp, e6, hEm] at hgen; exact hgen
private lemma aP {x : ℝ} (hx : 0 ≤ x) :
    2 * x ≤ exp x - exp (-x) := by
  have hm : MonotoneOn (fun t => exp t - exp (-t) - 2 * t) (Set.Ici 0) := by
    refine eC (gB 0) (by fun_prop)
      (fun _ _ => DifferentiableAt.differentiableWithinAt (by fun_prop))
      fun t _ => ?_
    have hd : HasDerivAt (fun s => exp s - exp (-s) - 2 * s) (exp t + exp (-t) - 2) t :=
      (((ft t).sub (f5 t).exp).sub ((et t).const_mul 2)).congr_deriv (by ring)
    rw [hd.deriv, gx]; have hp := d3 t; have hne := hp.ne'
    have : exp t + (exp t)⁻¹ - 2 = (exp t - 1) ^ 2 / exp t := by field_simp; ring
    rw [this]; positivity
  have h0 := hm (eS.mpr le_rfl) hx hx; simp only [neg_zero, fm, sub_self, eJ] at h0; linarith
private lemma aQ :
    HasSum (fun r : ℕ => 1 / ((r + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6) := by
  have h := hasSum_zeta_two; rw [← hasSum_nat_add_iff' 1] at h; simpa using h
private lemma aR {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (K : ℕ) :
    (range K).sum (fun j => u ^ j) ≤ 1 / (1 - u) := by
  rw [geom_sum_eq hu1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  exact d0 (by linarith [eL hu0 K]) (by linarith)
private lemma aS {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (A B : ℕ) :
    (Icc A B).sum (fun k => u ^ k) ≤ u ^ A / (1 - u) := by
  by_cases hAB : A ≤ B
  · have hrew : (Icc A B).sum (fun k => u ^ k) = u ^ A * (range (B - A + 1)).sum (u ^ ·) := by
      rw [ed]; refine sum_bij (fun k _ => k - A) (fun k hk => d8.mpr (by have := d2.mp hk; omega))
        (fun _ h1 _ h2 _ => by have := d2.mp h1; have := d2.mp h2; omega)
        (fun j hj => ⟨A + j, d2.mpr ⟨by omega, by have := d8.mp hj; omega⟩, by omega⟩)
        fun k hk => by rw [← pow_add, Nat.add_sub_of_le (d2.mp hk).1]
    rw [hrew, ← mul_one_div]; exact dW (aR hu0 hu1 _) (eL hu0 A)
  · rw [Icc_eq_empty hAB, sum_empty]; exact fh (eL hu0 A) (by linarith)
private lemma aT {y : ℝ} (hy : 0 < y) :
    HasSum (fun r : ℕ => exp (-(((r + 1 : ℕ) : ℝ) * y)) / ((r + 1 : ℕ) : ℝ))
      (-log (1 - exp (-y))) := by
  have habs : |exp (-y)| < 1 := by
    rw [eR (d3 _)]; exact d9.mpr (neg_lt_zero.mpr hy)
  refine (hasSum_pow_div_log_of_abs_lt_one habs).congr_fun fun r => ?_
  rw [← ea]; push_cast; congr 2; ring
private lemma aU {a : ℝ} (ha : 0 < a) :
    exp (-a) / (1 - exp (-a)) = 1 / (exp a - 1) := by
  have h1 : 1 - exp (-a) ≠ 0 := ne_of_gt (eK.mpr (d9.mpr (neg_lt_zero.mpr ha)))
  have h2 : exp a - 1 ≠ 0 := ne_of_gt (eK.mpr (one_lt_exp_iff.mpr ha))
  rw [div_eq_div_iff h1 h2, eY, go, eO, ← eP, fJ, fm]
private lemma aV (K : ℕ) {β : ℝ} (hβ : 0 < β) :
    (Icc 1 K).sum (fun k => -log (1 - exp (-((k : ℝ) * β)))) ≤ π ^ 2 / (6 * β) := by
  have hsum : HasSum (fun r : ℕ => (Icc 1 K).sum fun k =>
      exp (-(((r + 1 : ℕ) : ℝ) * ((k : ℝ) * β))) / ((r + 1 : ℕ) : ℝ))
      ((Icc 1 K).sum fun k => -log (1 - exp (-((k : ℝ) * β)))) :=
    hasSum_sum fun k hk => aT (fr (ec.mpr (d2.mp hk).1) hβ)
  have hz : HasSum (fun r : ℕ => 1 / β * (1 / ((r + 1 : ℕ) : ℝ) ^ 2)) (π ^ 2 / (6 * β)) := by
    have := aQ.mul_left (1 / β); rwa [show 1 / β * (π ^ 2 / 6) = π ^ 2 / (6 * β) by ring] at this
  refine hasSum_le (fun r => ?_) hsum hz
  set a : ℝ := ((r + 1 : ℕ) : ℝ) * β; have ha : 0 < a := fr (ec.mpr (fO r)) hβ; rw [← sum_div]
  have hrew : (Icc 1 K).sum (fun k => exp (-(((r + 1 : ℕ) : ℝ) * ((k : ℝ) * β)))) =
      (Icc 1 K).sum fun k => exp (-a) ^ k :=
    d5 rfl fun k _ => by rw [← ea]; congr 1; simp only [a]; ring
  have hg : (Icc 1 K).sum (fun k => exp (-(((r + 1 : ℕ) : ℝ) * ((k : ℝ) * β)))) ≤ 1 / a := by
    rw [hrew]; refine dY (aS (d3 _).le (d9.mpr (neg_lt_zero.mpr ha)) 1 K) ?_
    rw [gN, aU ha]; exact eD ha (by linarith [eg a])
  refine dY (d0 hg (by positivity)) (gh ?_)
  simp only [a]; field_simp
private lemma aW (S : ℕ) {β : ℝ} (hβ : 0 < β) :
    (range (S + 1)).sum (fun j => -log (1 - exp (-(((2 * j + 1 : ℕ) : ℝ) * β)))) ≤
      π ^ 2 / (12 * β) := by
  have hsum : HasSum (fun r : ℕ => (range (S + 1)).sum fun j =>
      exp (-(((r + 1 : ℕ) : ℝ) * (((2 * j + 1 : ℕ) : ℝ) * β))) / ((r + 1 : ℕ) : ℝ))
      ((range (S + 1)).sum fun j => -log (1 - exp (-(((2 * j + 1 : ℕ) : ℝ) * β)))) :=
    hasSum_sum fun j _ => aT (fr (ec.mpr (fO (2 * j))) hβ)
  have hz : HasSum (fun r : ℕ => 1 / (2 * β) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2))
      (π ^ 2 / (12 * β)) := by
    have := aQ.mul_left (1 / (2 * β))
    rwa [show 1 / (2 * β) * (π ^ 2 / 6) = π ^ 2 / (12 * β) by ring] at this
  refine hasSum_le (fun r => ?_) hsum hz
  set a : ℝ := ((r + 1 : ℕ) : ℝ) * β; have ha : 0 < a := fr (ec.mpr (fO r)) hβ; rw [← sum_div]
  have hrew : (range (S + 1)).sum
      (fun j => exp (-(((r + 1 : ℕ) : ℝ) * (((2 * j + 1 : ℕ) : ℝ) * β)))) =
      exp (-a) * (range (S + 1)).sum fun j => exp (-(2 * a)) ^ j := by
    rw [ed]; refine d5 rfl fun j _ => ?_
    rw [← ea, ← eP]; congr 1; simp only [a]; push_cast; ring
  have h1 : exp (-a) * (1 / (1 - exp (-(2 * a)))) = 1 / (exp a - exp (-a)) := by
    have hd1 : 1 - exp (-(2 * a)) ≠ 0 := ne_of_gt (eK.mpr (d9.mpr (by linarith)))
    have hd2 : exp a - exp (-a) ≠ 0 := by linarith [aP ha.le]
    rw [mul_one_div, div_eq_div_iff hd1 hd2, eY, go, ← eP, ← eP, fJ, fm]; congr 2; ring
  have hg : (range (S + 1)).sum
      (fun j => exp (-(((r + 1 : ℕ) : ℝ) * (((2 * j + 1 : ℕ) : ℝ) * β)))) ≤ 1 / (2 * a) := by
    rw [hrew]; refine dY (dW (aR (d3 _).le (d9.mpr (by linarith)) _) (d3 _).le) ?_
    rw [h1]; exact eD (by linarith) (aP ha.le)
  refine dY (d0 hg (by positivity)) (gh ?_)
  simp only [a]; field_simp
private lemma aX {α : Type*} (U : Finset α) (I : Finset ℕ)
    (M W : ℕ) (c : α → ℕ → ℕ) (w : ℕ → ℕ) {β B : ℝ} (hβ : 0 < β)
    (hw_le : ∀ x ∈ U, I.sum (fun i => c x i * w i) ≤ W)
    (hc_le : ∀ x ∈ U, ∀ i ∈ I, c x i ≤ M) (hw_pos : ∀ i ∈ I, 0 < w i)
    (hinj : Set.InjOn (fun x (i : I) => c x i) U)
    (hlog : I.sum (fun i => -log (1 - exp (-((w i : ℕ) : ℝ) * β))) ≤ B) :
    (U.card : ℝ) ≤ exp ((W : ℝ) * β + B) := by
  classical
  set q := exp (-β); have hq0 : 0 ≤ q := (d3 _).le
  let φ : α → (i : I) → ℕ := fun x i => c x i
  have h1 : exp (-(W : ℝ) * β) * (U.card : ℝ) ≤
      U.sum fun x => I.prod fun i => (q ^ w i) ^ c x i := by
    rw [card_eq_sum_ones, gz, ed]; refine ee fun x hx => ?_
    have hp : I.prod (fun i => (q ^ w i) ^ c x i) =
        exp (-((I.sum fun i => c x i * w i : ℕ) : ℝ) * β) := by
      have ht : ∀ i ∈ I, (q ^ w i) ^ c x i = exp (-(((c x i * w i : ℕ) : ℝ) * β)) := fun i _ => by
        rw [← gs]; simp only [q, ← ea]; congr 1; push_cast; ring
      rw [fF rfl ht, ← exp_sum]; congr 1; rw [gz, neg_mul, gr, ← sum_neg_distrib]
    rw [fB, eO, hp]
    exact ei.mpr (by
      linarith [dX (eA.mpr (hw_le x hx)) hβ.le])
  have h2 : (U.sum fun x => I.prod fun i => (q ^ w i) ^ c x i) ≤
      (Fintype.piFinset fun _ : I => range (M + 1)).sum
        fun f => I.attach.prod fun i => (q ^ w i) ^ f i := by
    rw [← d5 rfl fun x (_ : x ∈ U) => prod_attach I fun i => (q ^ w i) ^ c x i,
      ← sum_image (f := fun f : (i : I) → ℕ => I.attach.prod fun i => (q ^ w i) ^ f i)
        (fun _ ha _ hb h => hinj ha hb h)]
    exact eT (image_subset_iff.mpr fun x hx => ep.mpr fun i =>
        d8.mpr (Nat.lt_succ_of_le (hc_le x hx i i.2)))
      (fun _ _ _ => gf fun _ _ => eL (eL hq0 _) _)
  have h3 : (univ : Finset I).prod (fun i => (range (M + 1)).sum fun m => (q ^ w i) ^ m) ≤
      exp B := by
    rw [univ_eq_attach, prod_attach I fun i => (range (M + 1)).sum fun m => (q ^ w i) ^ m]
    have hpr : I.prod (fun i => (range (M + 1)).sum fun m => (q ^ w i) ^ m) ≤
        I.prod fun i => (1 - exp (-((w i : ℕ) : ℝ) * β))⁻¹ := by
      refine pLP (fun _ _ => es fun _ _ => eL (eL hq0 _) _) fun i hi => ?_
      have heq : q ^ w i = exp (-((w i : ℕ) : ℝ) * β) := by
        simp only [q, ← ea]; congr 1; ring
      have hlt : q ^ w i < 1 := heq ▸ d9.mpr (by linarith [fr (ec.mpr (hw_pos i hi)) hβ])
      simpa [heq, one_div] using aR (eL hq0 _) hlt (M + 1)
    refine dY hpr (dY (gh ?_) (ei.mpr hlog))
    rw [exp_sum]; refine fF rfl fun i hi => ?_
    have hpos : 0 < 1 - exp (-((w i : ℕ) : ℝ) * β) :=
      eK.mpr (d9.mpr (by linarith [fr (ec.mpr (hw_pos i hi)) hβ]))
    rw [gx, exp_log hpos]
  rw [← univ_eq_attach, ← prod_univ_sum] at h2
  have htot := dW (dY h1 (dY h2 h3)) (d3 ((W : ℝ) * β)).le
  rwa [← ez, ← eP, neg_mul, f6, fm, eY, ← eP] at htot
private lemma aY {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    A * (π / sqrt (c * A)) + π ^ 2 / (c * (π / sqrt (c * A))) =
      π * sqrt (4 * A / c) := by
  have hs : 0 < sqrt (c * A) := fy.mpr (fr hc hA); have hpi := f0.ne'; have hsn := hs.ne'
  have h1 : A * (π / sqrt (c * A)) + π ^ 2 / (c * (π / sqrt (c * A))) =
      π * (2 * A / sqrt (c * A)) := by
    field_simp; rw [e9 A c, fT (fr hc hA).le]; ring
  rw [h1, ← gY (fh (by linarith) hs.le), div_pow, fT (fr hc hA).le]
  congr 2; field_simp; ring
private lemma aZ (n : ℕ) :
    (partitionCount n : ℝ) ≤ exp (π * sqrt (2 * (n : ℝ) / 3)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : partitionCount 0 = 1 := Fintype.card_unique
    simp [this]
  · have hβ : 0 < π / sqrt (6 * (n : ℝ)) := gG f0 (fy.mpr (by positivity))
    have hmem : ∀ (p : Nat.Partition n) {k}, k ∈ p.parts → k ∈ Icc 1 n := fun p {_} hk =>
      d2.mpr ⟨p.parts_pos hk, dY (Multiset.le_sum_of_mem hk) p.parts_sum.le⟩
    have hb := aX (univ : Finset (Nat.Partition n)) (Icc 1 n) n n
      (fun p k => Multiset.count k p.parts) id hβ
      (fun p _ => gh <| by
        rw [← sum_subset (fun _ hk => hmem p (ek.mp hk)) fun k _ hk => by
          simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hk)]]
        exact (af p.parts).symm.trans p.parts_sum)
      (fun p _ k hk => dY (ag p.parts (d2.mp hk).1) p.parts_sum.le)
      (fun _ hk => (d2.mp hk).1)
      (fun p1 _ p2 _ h => Nat.Partition.ext <| Multiset.ext.mpr fun k =>
        if hk : k ∈ Icc 1 n then congr_fun h ⟨k, hk⟩
        else by rw [e8.mpr (mt (hmem p1) hk), e8.mpr (mt (hmem p2) hk)])
      (B := π ^ 2 / (6 * (π / sqrt (6 * (n : ℝ)))))
      (by simpa [neg_mul, id] using aV n hβ)
    rw [partitionCount, ← card_univ]; refine dY hb (gh <| congr_arg exp ?_)
    rw [aY (ec.mpr hn) (by norm_num : (0 : ℝ) < 6)]; congr 2; ring
private lemma a3 (w : ℕ) :
    (reducedCoreCount w : ℝ) ≤
      ((w : ℝ) + 1) * exp (π * sqrt (2 * (w : ℝ) / 3)) := by
  set Cw : Finset (Σ m : ℕ, Nat.Partition m) := (range (2 * w + 1)).sigma fun m =>
    univ.filter fun p : Nat.Partition m => 1 ∉ p.parts ∧ reducedWeight p = w
  set Pw : Finset (Σ s : ℕ, Nat.Partition s) := (range (w + 1)).sigma fun s => univ
  let ψ : (Σ m : ℕ, Nat.Partition m) → Σ s : ℕ, Nat.Partition s := fun x =>
    let ms := (x.2.parts.filter fun k => 2 ≤ k).map fun k => k - 1
    ⟨ms.sum, ⟨ms, fun hk => by
      rcases Multiset.mem_map.mp hk with ⟨k, hkf, rfl⟩
      have := (Multiset.mem_filter.mp hkf).2; omega, rfl⟩⟩
  have hcard : Cw.card ≤ Pw.card := by
    refine card_le_card_of_injOn ψ ?_ ?_
    · rintro ⟨m, p⟩ hp
      rcases (dZ.mp (mem_sigma.mp hp).2).2 with ⟨h1, hrw⟩
      have hf : (p.parts.filter fun k => 2 ≤ k) = p.parts :=
        Multiset.filter_eq_self.mpr fun _ => aj h1
      have hle : ((p.parts.filter fun k => 2 ≤ k).map fun k => k - 1).sum ≤ w := by
        rw [hf, ae, ← hrw]; exact ay h1
      exact mem_sigma.mpr ⟨d8.mpr (Nat.lt_succ_of_le hle), gp _⟩
    · rintro ⟨m1, p1⟩ hp1 ⟨m2, p2⟩ hp2 heq
      have hms : (ψ ⟨m1, p1⟩).2.parts = (ψ ⟨m2, p2⟩).2.parts := by rw [heq]
      have hrec : ∀ {m} {p : Nat.Partition m}, 1 ∉ p.parts →
          ((p.parts.filter fun k => 2 ≤ k).map fun k => k - 1).map (fun j => j + 1) = p.parts :=
        fun h1 => by
          rw [Multiset.filter_eq_self.mpr fun _ hk => aj h1 hk, Multiset.map_map]
          exact (Multiset.map_congr rfl fun k hk => by
            change k - 1 + 1 = k
            have := aj h1 hk; omega).trans (Multiset.map_id _)
      have hparts : p1.parts = p2.parts := by
        rw [← hrec (dZ.mp (mem_sigma.mp hp1).2).2.1, ← hrec (dZ.mp (mem_sigma.mp hp2).2).2.1]
        exact congr_arg (Multiset.map fun j => j + 1) hms
      exact aC hparts
  have hPw : Pw.card = (range (w + 1)).sum partitionCount := by simp [Pw]; rfl
  rw [card_sigma, hPw] at hcard; refine dY (eA.mpr hcard) ?_
  rw [gz]
  refine dY (ee fun s hs => dY (aZ s) (ei.mpr <| dW (sqrt_le_sqrt (y := 2 * (w : ℝ) / 3) ?_)
      f0.le)) (by simp [sum_const, Nat.cast_add, Nat.cast_one])
  have : (s : ℝ) ≤ w := eA.mpr (Nat.le_of_lt_succ (d8.mp hs)); linarith
private lemma a4 (M S : ℕ) :
    (((range (M + 1)).sigma fun m => univ.filter fun p : Nat.Partition m =>
      1 ∉ p.parts ∧ 2 * reducedWeight p - distinctMultSum p ≤ S).card : ℝ) ≤
      exp (π * sqrt ((S : ℝ) / 3)) := by
  set U : Finset (Σ m : ℕ, Nat.Partition m) := (range (M + 1)).sigma fun m =>
    univ.filter fun p : Nat.Partition m => 1 ∉ p.parts ∧ 2 * reducedWeight p - distinctMultSum p ≤ S
  have hpart_bd : ∀ {m} {p : Nat.Partition m}, 1 ∉ p.parts →
      2 * reducedWeight p - distinctMultSum p ≤ S → ∀ {k}, k ∈ p.parts → 2 ≤ k ∧ 2 * k - 3 ≤ S :=
    fun {m} {p} h1 hle {k} hk => ⟨aj h1 hk, dY (Nat.le_mul_of_pos_left _ (fq.mpr hk)) <|
        dY (single_le_sum (f := fun t => Multiset.count t p.parts * (2 * t - 3))
          (fun _ _ => fe _) (ek.mpr hk))
          (dY (az h1) hle)⟩
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · have h1 : U.card ≤ 1 := card_le_one.mpr fun ⟨m1, p1⟩ h1 ⟨m2, p2⟩ h2 => by
      have hemp : ∀ {m} {p : Nat.Partition m}, 1 ∉ p.parts →
          2 * reducedWeight p - distinctMultSum p ≤ 0 → p.parts = 0 := fun h1' hle =>
        Multiset.eq_zero_of_forall_notMem fun k hk => by have := hpart_bd h1' hle hk; omega
      have e1 := hemp (dZ.mp (mem_sigma.mp h1).2).2.1 (dZ.mp (mem_sigma.mp h1).2).2.2
      have e2 := hemp (dZ.mp (mem_sigma.mp h2).2).2.1 (dZ.mp (mem_sigma.mp h2).2).2.2
      exact aC (e1.trans e2.symm)
    have h1r : (U.card : ℝ) ≤ 1 := by exact_mod_cast h1
    simpa using h1r
  · have hβ : 0 < π / sqrt (12 * (S : ℝ)) := gG f0 (fy.mpr (by positivity))
    have hb := aX U (range (S + 1)) M S
      (fun x j => Multiset.count (j + 2) x.2.parts) (fun j => 2 * j + 1) hβ
      (fun ⟨m, p⟩ hp => by
        rcases (dZ.mp (mem_sigma.mp hp).2).2 with ⟨h1, hle⟩
        have hsub : p.parts.toFinset ⊆ (range (S + 1)).image (· + 2) := fun k hk => by
          have := hpart_bd h1 hle (ek.mp hk); exact gT.mpr ⟨k - 2, d8.mpr (by omega), by omega⟩
        have heq : ((range (S + 1)).sum fun j => Multiset.count (j + 2) p.parts * (2 * j + 1)) =
            p.parts.toFinset.sum fun k => Multiset.count k p.parts * (2 * k - 3) := by
          symm
          rw [sum_subset hsub fun k _ hk => by
            rw [e8.mpr (mt ek.mpr hk), zero_mul],
            sum_image fun _ _ _ _ h => by omega]
          exact d5 rfl fun j _ => congr_arg _ (by omega : 2 * (j + 2) - 3 = 2 * j + 1)
        exact heq ▸ dY (az h1) hle)
      (fun ⟨m, p⟩ hx j _ => dY (dY (ag p.parts (fO _)) p.parts_sum.le)
        (Nat.le_of_lt_succ (d8.mp (mem_sigma.mp hx).1)))
      (fun _ _ => fO _)
      (fun ⟨m1, p1⟩ hx1 ⟨m2, p2⟩ hx2 h => by
        rcases (dZ.mp (mem_sigma.mp hx1).2).2 with ⟨h1a, hlea⟩
        rcases (dZ.mp (mem_sigma.mp hx2).2).2 with ⟨h1b, hleb⟩
        have hp : p1.parts = p2.parts := Multiset.ext.mpr fun k => by
          by_cases hk : 2 ≤ k ∧ k - 2 < S + 1
          · simpa [Nat.sub_add_cancel hk.1] using congr_fun h ⟨k - 2, d8.mpr hk.2⟩
          · rw [e8.mpr fun hm => hk (by have := hpart_bd h1a hlea hm; omega),
              e8.mpr fun hm => hk (by have := hpart_bd h1b hleb hm; omega)]
        exact aC hp)
      (dY (gh <| d5 rfl fun j _ => by rw [neg_mul]) (aW S hβ))
    refine dY hb (gh <| congr_arg exp ?_)
    rw [aY (ec.mpr hS) (show (0 : ℝ) < 12 by norm_num)]; congr 2; ring
private def a5 {m : ℕ} (p : Nat.Partition m) (r : ℕ) :
    Nat.Partition (m - r * ai p r) where
  parts := p.parts.filter fun k => Multiset.count k p.parts ≠ r
  parts_pos hk := p.parts_pos (Multiset.mem_of_mem_filter hk)
  parts_sum := by
    set s := p.parts.filter fun k => Multiset.count k p.parts = r; have h1 := congr_arg Multiset.sum
      (Multiset.filter_add_not (fun k => Multiset.count k p.parts = r) p.parts)
    rw [Multiset.sum_add, p.parts_sum] at h1; have hfib : s.sum = r * ai p r := by
      rw [af, ai, ed]; rcases Nat.eq_zero_or_pos r with rfl | _
      · simp only [zero_mul, sum_const_zero]
        refine fI fun k hk => ?_
        rcases Multiset.mem_filter.mp (ek.mp hk) with ⟨hm, hc⟩; exact absurd (fq.mpr hm) (by omega)
      · have htf : s.toFinset = ah p r := by ext k; simp [s, ah]
        rw [htf]; refine d5 rfl fun k hk => ?_
        have hc := (dZ.mp hk).2
        have hcs : Multiset.count k s = r := by rw [Multiset.count_filter, if_pos hc, hc]
        rw [hcs, id]
    change s.sum + (p.parts.filter fun k => Multiset.count k p.parts ≠ r).sum = m at h1; omega
private lemma a6 {m : ℕ} {p : Nat.Partition m} (h1 : 1 ∉ p.parts) (r : ℕ) :
    1 ∉ (a5 p r).parts := fun h => h1 (Multiset.mem_of_mem_filter h)
private lemma a7 {m : ℕ} {p : Nat.Partition m} {r : ℕ} (hr : r ∈ distinctMultSet p) :
    reducedWeight (a5 p r) = reducedWeight p - r * (ai p r - 1) := by
  have hdms : distinctMultSet (a5 p r) = (distinctMultSet p).erase r := by
    ext t; simp only [aa, mem_erase]; constructor
    · rintro ⟨ht, k, rfl⟩
      by_cases hkr : Multiset.count k p.parts = r
      · rw [a5, Multiset.count_filter, if_neg (fun h => h hkr)] at ht; omega
      · rw [a5, Multiset.count_filter, if_pos hkr] at ht ⊢
        exact ⟨hkr, ht, k, rfl⟩
    · rintro ⟨htr, ht, k, rfl⟩
      exact ⟨ht, k, by rw [a5, Multiset.count_filter, if_pos htr]⟩
  have hsum : distinctMultSum (a5 p r) + r = distinctMultSum p := by
    rw [distinctMultSum, hdms, add_comm]; exact fS _ id hr
  have hfb1 := al hr; have hlrw : r * (ai p r - 1) ≤ reducedWeight p := by
    rw [au p]; exact single_le_sum (f := fun t => t * (ai p t - 1)) (fun _ _ => fe _) hr
  have hlm : r * ai p r ≤ m := by
    conv_rhs => rw [ap p]
    exact single_le_sum (f := fun t => t * ai p t) (fun _ _ => fe _) hr
  have hrel : r * (ai p r - 1) + r = r * ai p r := by
    rw [← Nat.mul_add_one, gc hfb1]
  have := aq p; simp only [reducedWeight] at hlrw ⊢; omega
private lemma a8 (N n rmin B : ℕ) (hrmin : 1 ≤ rmin)
    (hNB : N < B * rmin ∨ (B = 3 ∧ N ≤ 3 * rmin)) :
    ((range (2 * N + 1)).sigma fun m => univ.filter fun p : Nat.Partition m =>
      1 ∉ p.parts ∧ reducedWeight p = N ∧ distinctMultSum p ≤ n ∧
        rmin ≤ n - distinctMultSum p ∧ n - distinctMultSum p ∈ distinctMultSet p).card ≤
      (if B = 3 ∧ N ≤ 3 * rmin then 3 else 2 ^ B) *
        (range (N - rmin + 1)).sum reducedCoreCount := by
  set Ehi : Finset (Σ m : ℕ, Nat.Partition m) := (range (2 * N + 1)).sigma fun m =>
    univ.filter fun p : Nat.Partition m => 1 ∉ p.parts ∧ reducedWeight p = N ∧
      distinctMultSum p ≤ n ∧ rmin ≤ n - distinctMultSum p ∧
      n - distinctMultSum p ∈ distinctMultSet p
  set V : Finset (Σ m : ℕ, Nat.Partition m) := (range (N - rmin + 1)).biUnion fun w =>
    (range (2 * w + 1)).sigma fun m =>
      univ.filter fun q : Nat.Partition m => 1 ∉ q.parts ∧ reducedWeight q = w
  have hV : V.card = (range (N - rmin + 1)).sum reducedCoreCount := by
    rw [card_biUnion]
    · exact d5 rfl fun _ _ => card_sigma _ _
    · intro w1 _ w2 _ hne s h1 h2 x hx
      exact (hne ((dZ.mp (mem_sigma.mp (h1 hx)).2).2.2.symm.trans
        (dZ.mp (mem_sigma.mp (h2 hx)).2).2.2)).elim
  let dr : (Σ m : ℕ, Nat.Partition m) → Σ m : ℕ, Nat.Partition m := fun x =>
    let r := n - distinctMultSum x.2
    ⟨x.1 - r * ai x.2 r, a5 x.2 r⟩
  have hfb_mul : ∀ {m} (p : Nat.Partition m) {r}, r ∈ distinctMultSet p →
      r * (ai p r - 1) ≤ reducedWeight p := fun {_} p {_} hr => by
    rw [au p]; exact single_le_sum (f := fun t => t * (ai p t - 1)) (fun _ _ => fe _) hr
  have hdr : ∀ x ∈ Ehi, dr x ∈ V := fun ⟨m, p⟩ hx => by
    rcases (dZ.mp (mem_sigma.mp hx).2).2 with ⟨h1, hrw, _, hge, hmem⟩
    set r := n - distinctMultSum p; have hq1 := a6 h1 r
    have hqrw : reducedWeight (a5 p r) = N - r * (ai p r - 1) := by
      rw [a7 hmem, hrw]
    have hrm : r ≤ r * (ai p r - 1) := Nat.le_mul_of_pos_right r (Nat.sub_pos_of_lt (am h1 hmem))
    have hge' : rmin ≤ r := hge; have hqle : reducedWeight (a5 p r) < N - rmin + 1 := by omega
    have hqm : m - r * ai p r < 2 * reducedWeight (a5 p r) + 1 := Nat.lt_succ_of_le (aw hq1)
    exact mem_biUnion.mpr ⟨reducedWeight (a5 p r), d8.mpr hqle,
      mem_sigma.mpr ⟨d8.mpr hqm, dZ.mpr ⟨gp _, hq1, rfl⟩⟩⟩
  have hrec : ∀ x1 ∈ Ehi, ∀ x2 ∈ Ehi,
      ah x1.2 (n - distinctMultSum x1.2) = ah x2.2 (n - distinctMultSum x2.2) →
      dr x1 = dr x2 → x1 = x2 := by
    rintro ⟨m1, p1⟩ hx1 ⟨m2, p2⟩ hx2 hfib hdrop
    rcases (dZ.mp (mem_sigma.mp hx1).2).2 with ⟨h1a, hrwa, _, _, hma⟩
    rcases (dZ.mp (mem_sigma.mp hx2).2).2 with ⟨_, hrwb, _, _, hmb⟩
    set r1 := n - distinctMultSum p1; set r2 := n - distinctMultSum p2
    have hfbs : ai p1 r1 = ai p2 r2 := by simp [ai, hfib]
    have hfb2 := am h1a hma; have hqp : (a5 p1 r1).parts = (a5 p2 r2).parts :=
      congr_arg (fun z : Σ t : ℕ, Nat.Partition t => z.2.parts) hdrop
    have hqrw : reducedWeight (a5 p1 r1) = reducedWeight (a5 p2 r2) :=
      congr_arg (fun z : Σ t : ℕ, Nat.Partition t => reducedWeight z.2) hdrop
    have h1 : r1 * (ai p1 r1 - 1) ≤ N := hrwa ▸ hfb_mul p1 hma
    have h2 : r2 * (ai p1 r1 - 1) ≤ N := hfbs ▸ hrwb ▸ hfb_mul p2 hmb
    rw [a7 hma, a7 hmb, hrwa, hrwb, ← hfbs] at hqrw
    have hreq : r1 = r2 := Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hfb2)
      (by set d := ai p1 r1 - 1; omega)
    have hp : p1.parts = p2.parts := Multiset.ext.mpr fun k => by
      by_cases hk : k ∈ ah p1 r1
      · have hk2 : k ∈ ah p2 r2 := hfib ▸ hk
        rw [(dZ.mp hk).2, (dZ.mp hk2).2, hreq]
      · have hnr : ∀ {mt} {pt : Nat.Partition mt} {rt}, rt ∈ distinctMultSet pt →
            k ∉ ah pt rt → Multiset.count k pt.parts ≠ rt := fun hmt hkt hc =>
          hkt (dZ.mpr ⟨ek.mpr (fq.mp (hc ▸ ab hmt)), hc⟩)
        have hc := congr_arg (Multiset.count k) hqp
        rwa [a5, a5, Multiset.count_filter, Multiset.count_filter,
          if_pos (hnr hma hk), if_pos (hnr hmb (hfib ▸ hk))] at hc
    exact aC hp
  by_cases hcase : B = 3 ∧ N ≤ 3 * rmin
  · have hc3 : (Icc 2 4).card = 3 := by rw [fP]
    rw [if_pos hcase, ← hV, ← hc3, ← card_product]
    have hfb4 : ∀ x ∈ Ehi, ai x.2 (n - distinctMultSum x.2) ≤ 4 :=
      fun ⟨m, p⟩ hx => by
        rcases (dZ.mp (mem_sigma.mp hx).2).2 with ⟨h1, hrw, _, hge, hmem⟩
        have hp := dY (hrw ▸ hfb_mul p hmem) (dY hcase.2 (fj 3 hge))
        have hrp : 0 < n - distinctMultSum p := fD Nat.one_pos (dY hrmin hge)
        have hfb2 := am h1 hmem; have h3 : ai p (n - distinctMultSum p) - 1 ≤ 3 :=
          le_of_mul_le_mul_left (by simpa [mul_comm] using hp) hrp
        exact Nat.le_add_of_sub_le h3
    exact card_le_card_of_injOn (fun x => (ai x.2 (n - distinctMultSum x.2), dr x))
      (fun x hx => mem_product.mpr ⟨d2.mpr ⟨am
        (dZ.mp (mem_sigma.mp hx).2).2.1 (dZ.mp (mem_sigma.mp hx).2).2.2.2.2.2,
        hfb4 x hx⟩, hdr x hx⟩)
      fun x1 h1 x2 h2 heq => hrec x1 h1 x2 h2 (by
        rw [ao (dZ.mp (mem_sigma.mp h1).2).2.1 (dZ.mp (mem_sigma.mp h1).2).2.2.2.2.2 (hfb4 x1 h1),
          ao (dZ.mp (mem_sigma.mp h2).2).2.1 (dZ.mp (mem_sigma.mp h2).2).2.2.2.2.2 (hfb4 x2 h2)]
        exact congr_arg singleton (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
  · rw [if_neg hcase, ← hV]
    have hlt := hNB.resolve_right hcase; have hpow : (Icc 1 B).powerset.card = 2 ^ B := by
      rw [card_powerset, fP, fL]
    rw [← hpow, ← card_product]
    refine card_le_card_of_injOn (fun x => (ah x.2 (n - distinctMultSum x.2), dr x))
      (fun ⟨m, p⟩ hx => ?_) fun x1 h1 x2 h2 h =>
        hrec x1 h1 x2 h2 (congr_arg Prod.fst h) (congr_arg Prod.snd h)
    rcases (dZ.mp (mem_sigma.mp hx).2).2 with ⟨h1, hrw, _, hge, hmem⟩
    have hp := lt_of_le_of_lt (hrw ▸ hfb_mul p hmem) (fD hlt (fj B hge))
    have : ai p (n - distinctMultSum p) - 1 < B :=
      lt_of_mul_lt_mul_left (by simpa [mul_comm] using hp) (fe _)
    refine mem_product.mpr ⟨mem_powerset.mpr fun k hk => d2.mpr ?_, hdr ⟨m, p⟩ hx⟩
    have hk2 := aj h1 (ek.mp (dZ.mp hk).1)
    have hkl : k ≤ ai p (n - distinctMultSum p) := single_le_sum (f := id) (fun _ _ => fe _) hk
    omega
private lemma a9 {L N : ℕ} {X : ℝ} (hLN : L ≤ N) (hLX : (L : ℝ) ≤ X) :
    (((range (L + 1)).sum reducedCoreCount : ℕ) : ℝ) ≤
      ((N : ℝ) + 1) ^ 2 * exp (π * sqrt (2 * X / 3)) := by
  rw [gz]
  refine dY (sum_le_sum (g := fun _ => ((N : ℝ) + 1) * exp (π * sqrt (2 * X / 3)))
    fun w hw => ?_) ?_
  · have hwL : w ≤ L := Nat.le_of_lt_succ (d8.mp hw)
    have hwX : (w : ℝ) ≤ X := dY (eA.mpr hwL) hLX
    exact dY (a3 w) (em (by exact_mod_cast Nat.add_le_add_right (dY hwL hLN) 1)
      (ei.mpr <| dW (fZ (by linarith)) f0.le)
      (d3 _).le (by positivity))
  · rw [fH, card_range, fi, sq, ez]
    exact dX (by exact_mod_cast Nat.add_le_add_right hLN 1) (by positivity)
private lemma ba (n : ℕ) :
    (collisionDefect n : ℝ) ≤
      4 * ((n : ℝ) + 1) ^ 2 * exp (2 * π * sqrt (n : ℝ) / 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : collisionDefect 0 = 0 := by
      have hz : ∀ p : Nat.Partition 0, 0 ∉ distinctMultSet p := fun _ h =>
        Nat.not_lt_zero 0 (ab h)
      simp [collisionDefect, hz]
    simp [h0]
  · classical
    set rmin := (n + 2) / 3
    set Eall : Finset (Σ m : ℕ, Nat.Partition m) := (range (2 * n + 1)).sigma fun m =>
      univ.filter fun p : Nat.Partition m =>
        1 ∉ p.parts ∧ reducedWeight p = n ∧ n - distinctMultSum p ∈ distinctMultSet p
    set Ehi := Eall.filter fun x => rmin ≤ n - distinctMultSum x.2
    set Elo := Eall.filter fun x => ¬rmin ≤ n - distinctMultSum x.2
    have hsp : collisionDefect n = Ehi.card + Elo.card := by
      rw [card_filter_add_card_filter_not]; exact (card_sigma _ _).symm
    have hexp : π * sqrt (2 * (2 * (n : ℝ) / 3) / 3) = 2 * π * sqrt (n : ℝ) / 3 := by
      have : 2 * (2 * (n : ℝ) / 3) / 3 = (2 / 3) ^ 2 * n := by ring
      rw [this, gQ (by positivity), gY (by norm_num)]; ring
    have hhi : (Ehi.card : ℝ) ≤ 3 * ((n : ℝ) + 1) ^ 2 * exp (2 * π * sqrt (n : ℝ) / 3) := by
      have hc := a8 n n rmin 3 (by omega) (Or.inr ⟨rfl, by omega⟩)
      rw [if_pos ⟨rfl, by omega⟩] at hc
      have hsub : Ehi.card ≤ _ := dY (card_le_card fun ⟨m, p⟩ hx => by
        rcases dZ.mp hx with ⟨hxe, hge⟩; rcases (dZ.mp (mem_sigma.mp hxe).2).2 with ⟨h1, hrw, hm⟩
        exact mem_sigma.mpr ⟨(mem_sigma.mp hxe).1, dZ.mpr ⟨gp _, h1, hrw, hrw ▸ av h1, hge, hm⟩⟩) hc
      have hsr := a9 (L := n - rmin) (N := n) (X := 2 * n / 3) (by omega)
        (by have : (3 : ℝ) * ((n - rmin : ℕ) : ℝ) ≤ 2 * n := by
              exact_mod_cast (by omega : 3 * (n - rmin) ≤ 2 * n)
            linarith)
      rw [hexp] at hsr
      have hcr : (Ehi.card : ℝ) ≤ 3 * (((range (n - rmin + 1)).sum reducedCoreCount : ℕ) : ℝ) := by
        exact_mod_cast hsub
      linarith
    have hlo : (Elo.card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * exp (2 * π * sqrt (n : ℝ) / 3) := by
      have hsub : Elo ⊆ (range (2 * n + 1)).sigma fun m => univ.filter fun p : Nat.Partition m =>
          1 ∉ p.parts ∧ 2 * reducedWeight p - distinctMultSum p ≤ 4 * n / 3 := fun ⟨m, p⟩ hx => by
        rcases dZ.mp hx with ⟨hxe, hlt⟩; rcases (dZ.mp (mem_sigma.mp hxe).2).2 with ⟨h1, hrw, _⟩
        have := av h1; exact mem_sigma.mpr ⟨(mem_sigma.mp hxe).1, dZ.mpr ⟨gp _, h1, by omega⟩⟩
      have hS : ((4 * n / 3 : ℕ) : ℝ) / 3 ≤ 2 * (2 * (n : ℝ) / 3) / 3 := by
        have : 3 * ((4 * n / 3 : ℕ) : ℝ) ≤ 4 * n := by exact_mod_cast Nat.mul_div_le (4 * n) 3
        linarith
      have h1 : (Elo.card : ℝ) ≤ exp (2 * π * sqrt (n : ℝ) / 3) :=
        hexp ▸ dY (eA.mpr (card_le_card hsub)) (dY (a4 (2 * n) (4 * n / 3))
            (ei.mpr <| dW (fZ hS) f0.le))
      refine dY h1 (fa (d3 _).le ?_)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      simpa using d4 zero_le_one hn1 2
    rw [hsp, Nat.cast_add]; linarith
private lemma bb (c : ℕ) (hc : 2 ≤ c) (b : ℤ) (n : ℕ)
    (hn : max 1 (3 * b.natAbs + 1) ≤ n) :
    (forwardCollisionDefect c b n : ℝ) + (reverseCollisionDefect c b n : ℝ) ≤
      ((2 : ℝ) ^ (3 * c) * ((((c - 1 : ℕ) : ℝ) * (n : ℝ) + (b : ℝ)) + 1) ^ 2 + 2) * exp (π * sqrt
          (2 * ((((c : ℝ) - 4 / 3) * (n : ℝ) + (b : ℝ))) / 3)) := by
  have hnb : 3 * b.natAbs + 1 ≤ n := dY (le_max_right _ _) hn
  have hcn : (n : ℤ) ≤ ((c - 1 : ℕ) : ℤ) * n := fa (by omega) (by omega)
  have hN_int : 0 ≤ ((c - 1 : ℕ) : ℤ) * n + b := by omega
  have hM_int : 0 ≤ (c : ℤ) * n + b := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : (2 : ℤ) ≤ c) (by omega : (0 : ℤ) ≤ n); omega
  set N := (((c - 1 : ℕ) : ℤ) * n + b).toNat; set M := ((c : ℤ) * n + b).toNat
  have hzN : (N : ℤ) = ((c - 1 : ℕ) : ℤ) * n + b := Int.toNat_of_nonneg hN_int
  have hN_cast : (N : ℝ) = ((c - 1 : ℕ) : ℝ) * n + b := by exact_mod_cast hzN
  have hc1 : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
    rw [f8 (by omega : 1 ≤ c), fB]
  have hc1z : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
  set rmin := (n + 2) / 3; have hNlt : N < 3 * c * rmin := by
    have : (N : ℤ) < (c : ℤ) * n := by rw [hzN, hc1z, sub_mul, eY]; omega
    have : c * n ≤ c * (3 * rmin) := fj c (by omega)
    have : c * (3 * rmin) = 3 * c * rmin := by ring
    omega
  set X : ℝ := ((c : ℝ) - 4 / 3) * n + b; have hX0 : 0 ≤ X := by
    have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
    have hab : |(b : ℝ)| = (b.natAbs : ℝ) := by simp [← Int.cast_abs]
    have h1 : 3 * |(b : ℝ)| + 1 ≤ n := by rw [hab]; exact_mod_cast hnb
    have h2 := dX (by linarith : (2 / 3 : ℝ) ≤ c - 4 / 3) (ef n)
    simp only [X]; linarith [neg_abs_le (b : ℝ)]
  classical
  set Ef : Finset (Σ m : ℕ, Nat.Partition m) := (range (2 * N + 1)).sigma fun m =>
    univ.filter fun p : Nat.Partition m => 1 ∉ p.parts ∧ reducedWeight p = N ∧
      (n < distinctMultSum p ∨ n - distinctMultSum p ∈ distinctMultSet p)
  set Ef_hi := Ef.filter fun x => distinctMultSum x.2 ≤ n ∧ rmin ≤ n - distinctMultSum x.2
  set Ef_lo := Ef.filter fun x => ¬(distinctMultSum x.2 ≤ n ∧ rmin ≤ n - distinctMultSum x.2)
  have hsp : forwardCollisionDefect c b n = Ef_hi.card + Ef_lo.card := by
    rw [card_filter_add_card_filter_not]; exact (card_sigma _ _).symm
  have hhi : (Ef_hi.card : ℝ) ≤
      (2 : ℝ) ^ (3 * c) * ((N : ℝ) + 1) ^ 2 * exp (π * sqrt (2 * X / 3)) := by
    have hc0 := a8 N n rmin (3 * c) (by omega) (Or.inl hNlt)
    rw [if_neg fun h => by omega] at hc0
    have hsub : Ef_hi.card ≤ 2 ^ (3 * c) * (range (N - rmin + 1)).sum reducedCoreCount := by
      refine dY (card_le_card ?_) hc0; rintro ⟨m, p⟩ hx
      rcases dZ.mp hx with ⟨hxe, hle, hge⟩; rcases mem_sigma.mp hxe with ⟨hm, hp⟩
      rcases (dZ.mp hp).2 with ⟨h1, hrw, ho⟩
      exact mem_sigma.mpr ⟨hm, dZ.mpr ⟨gp _, h1, hrw, hle, hge, ho.resolve_left (not_lt.mpr hle)⟩⟩
    have hNX : ((N - rmin : ℕ) : ℝ) ≤ X := by
      have hrN : rmin ≤ N := by omega
      have hr3 : (n : ℝ) ≤ 3 * rmin := by exact_mod_cast (by omega : n ≤ 3 * rmin)
      rw [f8 hrN, hN_cast, hc1]; simp only [X]; linarith
    have hcr : (Ef_hi.card : ℝ) ≤
        (2 : ℝ) ^ (3 * c) * (((range (N - rmin + 1)).sum reducedCoreCount : ℕ) : ℝ) := by
      exact_mod_cast hsub
    refine dY hcr ?_
    rw [ez]; exact dW (a9 (by omega) hNX) (by positivity)
  set S := Nat.floor (2 * X); have hodd : ∀ {K} (E : Finset (Σ m : ℕ, Nat.Partition m)),
      (∀ x ∈ E, x.1 ≤ K ∧ 1 ∉ x.2.parts ∧ 2 * reducedWeight x.2 - distinctMultSum x.2 ≤ S) →
      (E.card : ℝ) ≤ exp (π * sqrt (2 * X / 3)) := fun {K} E hE =>
    dY (eA.mpr <| card_le_card (t := (range (K + 1)).sigma fun m =>
      univ.filter fun p : Nat.Partition m =>
        1 ∉ p.parts ∧ 2 * reducedWeight p - distinctMultSum p ≤ S) fun ⟨m, p⟩ hx => by
      rcases hE ⟨m, p⟩ hx with ⟨hm, h1, hs⟩
      exact mem_sigma.mpr ⟨d8.mpr (Nat.lt_succ_of_le hm), dZ.mpr ⟨gp _, h1, hs⟩⟩)
      (dY (a4 K S) (ei.mpr <| dW (fZ (by linarith [fA (show 0 ≤ 2 * X by positivity)])) f0.le))
  have hlo : (Ef_lo.card : ℝ) ≤ exp (π * sqrt (2 * X / 3)) := hodd (K := 2 * N) Ef_lo
    fun ⟨m, p⟩ hx => by
      rcases dZ.mp hx with ⟨hxe, hnot⟩; rcases (dZ.mp (mem_sigma.mp hxe).2).2 with ⟨h1, hrw, _⟩
      have h3R : (2 : ℝ) * n < 3 * distinctMultSum p := by
        exact_mod_cast (by
          by_cases h : distinctMultSum p ≤ n
          · have : n - distinctMultSum p < (n + 2) / 3 := not_le.mp (mt (And.intro h) hnot)
            omega
          · omega : 2 * n < 3 * distinctMultSum p)
      have hle : distinctMultSum p ≤ 2 * N := dY (hrw ▸ av h1) (Nat.le_mul_of_pos_left N eV)
      refine ⟨Nat.le_of_lt_succ (d8.mp (mem_sigma.mp hxe).1), h1, fG ?_⟩
      rw [hrw, f8 hle, gP, Nat.cast_ofNat, hN_cast, hc1]; simp only [X]; linarith
  have hEr : (reverseCollisionDefect c b n : ℝ) ≤ exp (π * sqrt (2 * X / 3)) := by
    rw [reverseCollisionDefect, ← card_sigma]; refine hodd (K := M) _ fun ⟨m, p⟩ hx => ?_
    rcases (dZ.mp (mem_sigma.mp hx).2).2 with ⟨h1, hR, _⟩; have hmM := d8.mp (mem_sigma.mp hx).1
    have hMN : M = N + n := by
      have hzM := Int.toNat_of_nonneg hM_int
      exact_mod_cast (by rw [hzM, hzN, hc1z, sub_mul, eY]; ring : (M : ℤ) = N + n)
    have hrwN : reducedWeight p ≤ N := by
      rw [reducedWeight]; refine Nat.sub_le_of_le_add (dY (le_of_lt hmM) ?_)
      change M ≤ _; rw [hMN, ← hR]
    have h2rw : 2 * reducedWeight p - distinctMultSum p ≤ 2 * N - n := by
      rw [hR]; exact Nat.sub_le_sub_right (fj 2 hrwN) n
    have hn2N : n ≤ 2 * N := by omega
    refine ⟨by omega, h1, fG <| dY (eA.mpr h2rw) ?_⟩
    rw [f8 hn2N, gP, Nat.cast_ofNat, hN_cast, hc1]; simp only [X]; linarith
  rw [hsp, Nat.cast_add, ← hN_cast]; linarith
private noncomputable def bc (x : ℝ) : ℝ :=
  if x = 0 then 0 else -log ((1 - exp (-x)) / x)
private noncomputable def bd (x : ℝ) : ℝ := if x = 0 then 1 / 2 else 1 / x - 1 / (exp x - 1)
private noncomputable def be (x : ℝ) : ℝ := if x = 0 then 1 else (1 - exp (-x)) / x
private lemma bf {x : ℝ} (hx : 0 ≤ x) : 0 < be x := by
  by_cases h0 : x = 0
  · simp [be, h0]
  · have hp := lt_of_le_of_ne hx (Ne.symm h0)
    simp only [be, if_neg h0]; exact gG (eK.mpr (d9.mpr (neg_lt_zero.mpr hp))) hp
private lemma bg : ContinuousOn be (Set.Ici 0) := by
  intro x hx; by_cases hx0 : x = 0
  · subst hx0; rw [ContinuousWithinAt, be, if_pos rfl]
    have hd : HasDerivAt (fun t : ℝ => -exp (-t)) 1 0 :=
      (((et (0 : ℝ)).neg.exp).neg).congr_deriv (by norm_num)
    have hs : Tendsto be (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
      hd.tendsto_slope_zero_right.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp [be, ht.ne', smul_eq_mul, div_eq_inv_mul, sub_eq_add_neg, add_comm])
    rw [Metric.tendsto_nhdsWithin_nhds] at hs ⊢; intro ε hε; rcases hs ε hε with ⟨δ, hδ, hb⟩
    refine ⟨δ, hδ, fun t ht htd => ?_⟩
    by_cases ht0 : t = 0
    · simpa [be, ht0] using hε
    · exact hb (lt_of_le_of_ne ht (Ne.symm ht0)) htd
  · have hxp := lt_of_le_of_ne hx (Ne.symm hx0)
    exact (((continuousAt_const.sub (continuous_exp.comp continuous_neg).continuousAt).div
      continuousAt_id hx0).congr (by
        filter_upwards [lt_mem_nhds hxp] with t ht
        exact (if_neg (ne_of_gt ht)).symm)).continuousWithinAt
private lemma bh : ContinuousOn bc (Set.Ici 0) := by
  refine ((bg.log fun x hx => (bf hx).ne').neg).congr fun x _ => ?_
  by_cases h0 : x = 0
  · simp [bc, be, h0]
  · simp [bc, be, h0]
private lemma bi : exp (-1) ≤ 1 / 2 := by
  rw [gx, fg]; exact eD eV (by linarith [eg (1 : ℝ)])
private lemma bj {t : ℝ} (ht : 0 ≤ t) : exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have hm : MonotoneOn (fun s => 1 - s + s ^ 2 / 2 - exp (-s)) (Set.Ici 0) := by
    refine eC (gB 0) (by fun_prop)
      (fun _ _ => DifferentiableAt.differentiableWithinAt (by fun_prop))
      fun s _ => ?_
    have hd : HasDerivAt (fun r => 1 - r + r ^ 2 / 2 - exp (-r)) (-1 + s + exp (-s)) s :=
      ((((gL s (1 : ℝ)).sub (et s)).add
        ((eX 2 s).div_const 2)).sub (f5 s).exp).congr_deriv (by ring)
    rw [hd.deriv]; linarith [eg (-s)]
  have h0 := hm (eS.mpr le_rfl) ht ht; norm_num [fm] at h0; linarith
private lemma bk {x : ℝ} (hx : 0 ≤ x) : x ^ 2 * exp x ≤ (exp x - 1) ^ 2 := by
  have hs : x ≤ exp (x / 2) - exp (-(x / 2)) := by
    linarith [aP ((fh hx zero_le_two))]
  have hm : (exp (x / 2) - exp (-(x / 2))) * exp (x / 2) = exp x - 1 := by
    rw [sub_mul, ← eP, ← eP, add_halves, fJ, fm]
  have he : exp x = exp (x / 2) * exp (x / 2) := by rw [← eP, add_halves]
  calc x ^ 2 * exp x ≤ (exp (x / 2) - exp (-(x / 2))) ^ 2 * exp x :=
        dX (d4 hx hs 2) (d3 x).le
    _ = (exp x - 1) ^ 2 := by rw [← hm, show exp x = exp (x / 2) ^ 2 by rw [sq, he]]; ring
private lemma bl {f : ℝ → ℝ} (h : AntitoneOn f (Set.Ioi 0))
    (h0 : ∀ x, 0 < x → f x ≤ f 0) : AntitoneOn f (Set.Ici 0) := fun a ha b _ hab => by
  by_cases ha0 : a = 0
  · subst ha0; by_cases hb0 : b = 0
    · exact hb0 ▸ le_rfl
    · exact h0 b (lt_of_le_of_ne hab (Ne.symm hb0))
  · have hap := lt_of_le_of_ne ha (Ne.symm ha0)
    exact h hap (fD hap hab) hab
private lemma bm {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bd x ∧ bd x ≤ 1 / 2 := by
  by_cases hx0 : x = 0
  · simp [bd, hx0]
  · have hxp := lt_of_le_of_ne hx (Ne.symm hx0)
    have hep : 0 < exp x - 1 := eK.mpr (one_lt_exp_iff.mpr hxp); simp only [bd, if_neg hx0]
    refine ⟨eE.mpr (eD hxp (by linarith [eg x])), ?_⟩
    have hm : MonotoneOn (fun u => u * (exp u + exp (-u)) - (exp u - exp (-u))) (Set.Ici 0) := by
      refine eC (gB 0) (by fun_prop)
        (fun _ _ => DifferentiableAt.differentiableWithinAt (by fun_prop)) fun u hu => ?_
      rw [gO] at hu; have hd : HasDerivAt (fun t => t * (exp t + exp (-t)) - (exp t - exp (-t)))
          (u * (exp u - exp (-u))) u :=
        (((et u).mul ((ft u).add (et u).neg.exp)).sub ((ft u).sub (et u).neg.exp)).congr_deriv
          (by simp only [Pi.add_apply, Pi.neg_apply, id]; ring)
      rw [hd.deriv]; exact d7 hu.le (eE.mpr (ei.mpr (neg_le_self hu.le)))
    have h0 := dW (hm (eS.mpr le_rfl) (fh hx zero_le_two) (fh hx zero_le_two)) (d3 (x / 2)).le
    have h1 : exp (x / 2) * exp (x / 2) = exp x := by rw [← eP, add_halves]
    have h2 : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← eP, f6, fm]
    have hid : exp (x / 2) * (x / 2 * (exp (x / 2) + exp (-(x / 2))) -
        (exp (x / 2) - exp (-(x / 2)))) = (x * (exp x - 1) - 2 * (exp x - 1 - x)) / 2 := by
      linear_combination (x / 2 - 1) * h1 + (x / 2 + 1) * h2
    simp only [zero_mul, hid] at h0
    rw [div_sub_div _ _ hxp.ne' hep.ne', eI (fr hxp hep) eV]; linarith
private lemma bn {x : ℝ} (hx : 0 < x) :
    HasDerivAt bc (bd x) x := by
  have h1s : 0 < 1 - exp (-x) := eK.mpr (d9.mpr (neg_lt_zero.mpr hx))
  have hep : 0 < exp x - 1 := eK.mpr (one_lt_exp_iff.mpr hx)
  refine (HasDerivAt.congr_of_eventuallyEq (((((et x).neg.exp.const_sub 1).div (et x) hx.ne').log
      (gG h1s hx).ne').neg) ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t); simp [bc, ht.ne']
  · simp only [bd, if_neg hx.ne', Pi.neg_apply, Pi.div_apply, id, gx, fg]
    have := (d3 x).ne'; have := h1s.ne'; have := hep.ne'; have := hx.ne'; field_simp; ring
private lemma bo : AntitoneOn bd (Set.Ici 0) := by
  refine bl (gq (convex_Ioi 0) ?_ ?_ ?_) fun x hx => by
    simpa [bd] using (bm hx.le).2
  · refine ContinuousOn.congr (f := fun x => 1 / x - 1 / (exp x - 1)) ?_
      fun x hx => if_neg (ne_of_gt hx)
    exact (fp.div fM fun x hx => ne_of_gt hx).sub (fp.div (continuous_exp.continuousOn.sub fp)
        fun x hx => ne_of_gt (eK.mpr (one_lt_exp_iff.mpr hx)))
  · intro x hx
    have hxp : 0 < x := by rwa [interior_Ioi] at hx
    exact ((((hasDerivAt_inv hxp.ne').sub (((ft x).sub_const 1).inv
      (eK.mpr (one_lt_exp_iff.mpr hxp)).ne')).differentiableAt).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hxp] with t (ht : 0 < t)
        simp [bd, ht.ne', one_div])).differentiableWithinAt
  · intro x hx
    have hxp : 0 < x := by rwa [interior_Ioi] at hx
    have hep : 0 < exp x - 1 := eK.mpr (one_lt_exp_iff.mpr hxp)
    have hd : HasDerivAt bd (-(x ^ 2)⁻¹ + exp x / (exp x - 1) ^ 2) x :=
      (HasDerivAt.congr_of_eventuallyEq ((hasDerivAt_inv hxp.ne').sub
        (((ft x).sub_const 1).inv hep.ne')) (by
          filter_upwards [Ioi_mem_nhds hxp] with t (ht : 0 < t)
          simp [bd, ht.ne', one_div])).congr_deriv (by ring)
    rw [hd.deriv]; have : exp x / (exp x - 1) ^ 2 ≤ (x ^ 2)⁻¹ := by
      rw [fg, eI (fU hep 2) (sq_pos_of_pos hxp), eY, e9]; exact bk hxp.le
    linarith
private lemma bp {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    0 ≤ (∫ x in a..(a + ε), bc x) - ε * (bc a + bc (a + ε)) / 2 ∧
      (∫ x in a..(a + ε), bc x) - ε * (bc a + bc (a + ε)) / 2 ≤
        ε ^ 2 / 8 * (bd a - bd (a + ε)) := by
  have hc : ∀ u v, 0 ≤ u → u ≤ v → IntervalIntegrable bc MeasureTheory.volume u v :=
    fun u v hu huv => (bh.mono fun x hx => by
      rw [ev huv] at hx; exact eS.mpr (dY hu hx.1)).intervalIntegrable
  have hcl : ContinuousOn (fun t => bc (a + t)) (Set.Icc 0 (ε / 2)) :=
    bh.comp (continuous_const.add continuous_id).continuousOn fun t ht =>
      add_nonneg ha ht.1
  have hcr : ContinuousOn (fun t => bc (a + ε - t)) (Set.Icc 0 (ε / 2)) :=
    bh.comp (continuous_const.sub continuous_id).continuousOn fun t ht =>
      eS.mpr (by linarith [ht.2])
  have hkl : IntervalIntegrable (fun t => (ε / 2 - t) * bd (a + t))
      MeasureTheory.volume 0 (ε / 2) :=
    (AntitoneOn.intervalIntegrable fun x hx y hy hxy => by
      rw [ev (gm hε).le] at hx hy
      exact bo (eS.mpr (add_nonneg ha hx.1)) (eS.mpr (add_nonneg ha hy.1))
        (add_le_add_right hxy a)).continuousOn_mul (continuous_const.sub continuous_id).continuousOn
  have hkr : IntervalIntegrable (fun t => (ε / 2 - t) * bd (a + ε - t))
      MeasureTheory.volume 0 (ε / 2) :=
    (MonotoneOn.intervalIntegrable fun x hx y hy hxy => by
      rw [ev (gm hε).le] at hx hy
      exact bo (eS.mpr (by linarith [hy.2])) (eS.mpr (by linarith [hx.2]))
        (by linarith)).continuousOn_mul (continuous_const.sub continuous_id).continuousOn
  have hcil : IntervalIntegrable (fun t => bc (a + t) - bc a) MeasureTheory.volume 0 (ε / 2) :=
    (ContinuousOn.intervalIntegrable (by rwa [ev (gm hε).le])).sub eQ
  have hcir : IntervalIntegrable (fun t => bc (a + ε - t) - bc (a + ε))
      MeasureTheory.volume 0 (ε / 2) :=
    (ContinuousOn.intervalIntegrable (by rwa [ev (gm hε).le])).sub eQ
  have hsp := (er (hc a (a + ε / 2) ha (by linarith))
    (hc (a + ε / 2) (a + ε) (by linarith) (by linarith))).symm
  have h1 : (∫ t in (0 : ℝ)..(ε / 2), (bc (a + t) - bc a)) =
      (∫ x in a..(a + ε / 2), bc x) - ε / 2 * bc a := by
    rw [f4 (ContinuousOn.intervalIntegrable (by rwa [ev (gm hε).le]))
      eQ, integral_comp_add_left, e6, integral_const, fb]
    ring
  have h2 : (∫ t in (0 : ℝ)..(ε / 2), (bc (a + ε - t) - bc (a + ε))) =
      (∫ x in (a + ε / 2)..(a + ε), bc x) - ε / 2 * bc (a + ε) := by
    rw [f4 (ContinuousOn.intervalIntegrable (by rwa [ev (gm hε).le]))
      eQ, integral_comp_sub_left, sub_zero,
      (show a + ε - ε / 2 = a + ε / 2 by ring), integral_symm, integral_const, fb]
    ring
  have hibp1 := integral_eq_sub_of_hasDerivAt_of_le (gm hε).le ((fM.sub fp).mul (hcl.sub fp))
    (fun t ht => (((et t).sub_const (ε / 2)).mul (((bn (add_pos_of_nonneg_of_pos ha ht.1)).comp t
        ((et t).const_add a)).sub_const (bc a))).congr_deriv
      (by simp only [Function.comp_apply, id]; ring)) (hcil.sub hkl)
  rw [f4 hcil hkl] at hibp1
  simp only [Pi.mul_apply, Pi.sub_apply, id, sub_self, zero_mul, e6] at hibp1
  have hibp2 := integral_eq_sub_of_hasDerivAt_of_le (gm hε).le ((fM.sub fp).mul (hcr.sub fp))
    (fun t ht => (((et t).sub_const (ε / 2)).mul (((bn
      (show 0 < a + ε - t by linarith [ht.2])).comp t ((gL t (a + ε)).sub
        (et t))).sub_const (bc (a + ε)))).congr_deriv
      (by simp only [Function.comp_apply, id]; ring)) (hcir.add hkr)
  rw [integral_add hcir hkr] at hibp2
  simp only [Pi.mul_apply, Pi.sub_apply, id, sub_self, zero_mul, sub_zero] at hibp2
  have hsub_int : (∫ t in (0 : ℝ)..(ε / 2), (ε / 2 - t) * bd (a + t)) -
      (∫ t in (0 : ℝ)..(ε / 2), (ε / 2 - t) * bd (a + ε - t)) =
      ∫ t in (0 : ℝ)..(ε / 2),
        (ε / 2 - t) * (bd (a + t) - bd (a + ε - t)) := by
    rw [← f4 hkl hkr]; exact gK fun _ _ => by ring
  have hid : (∫ x in a..(a + ε), bc x) - ε * (bc a + bc (a + ε)) / 2 = ∫ t in (0 : ℝ)..(ε / 2),
        (ε / 2 - t) * (bd (a + t) - bd (a + ε - t)) := by linarith
  rw [hid]
  refine ⟨fV (gm hε).le fun t ht => d7 (by linarith [ht.2])
    (eE.mpr (bo (eS.mpr (by linarith [ht.1])) (eS.mpr (by linarith [ht.2]))
      (by linarith [ht.2]))), ?_⟩
  set C := bd a - bd (a + ε)
  refine dY (fk (gm hε).le (by
      simpa only [go] using hkl.sub hkr)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    (g := fun t => (ε / 2 - t) * C) fun t ht => dW
      (by
        have h1 := bo (eS.mpr ha) (eS.mpr (add_nonneg ha ht.1)) (le_add_of_nonneg_right ht.1)
        have h2 := bo (eS.mpr (show 0 ≤ a + ε - t by linarith [ht.2]))
          (eS.mpr (show 0 ≤ a + ε by linarith)) (by linarith [ht.1])
        simp only [C]; linarith) (by linarith [ht.2])) (gh ?_)
  rw [integral_eq_sub_of_hasDerivAt (f := fun s => (ε / 2 * s - s ^ 2 / 2) * C)
    (fun t _ => ((((et t).const_mul (ε / 2)).sub
      ((eX 2 t).div_const 2)).mul_const C).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring
private lemma bq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -log (1 - u) ≤ 2 * u := by
  have h1 : 1 ≤ (1 - u) * exp (2 * u) :=
    dY (by linarith [dW hu1 hu0] : 1 ≤ (1 - u) * (1 + 2 * u))
      (dW (by linarith [eg (2 * u)]) (by linarith))
  have h2 := dX h1 (d3 (-(2 * u))).le; rw [eY, ez, ← eP, f6, fm, eO] at h2
  have := log_le_log (d3 _) h2; rw [log_exp] at this; linarith
private lemma br {x : ℝ} (hx : 0 < x) :
    bc x = -log (1 - exp (-x)) + log x := by
  have h1s : 0 < 1 - exp (-x) := eK.mpr (d9.mpr (neg_lt_zero.mpr hx))
  simp only [bc, if_neg hx.ne', gZ h1s.ne' hx.ne']; ring
private lemma bs {X : ℝ} (hX : 0 ≤ X) :
    IntervalIntegrable (fun x => -log (1 - exp (-x))) MeasureTheory.volume 0 X :=
  (((bh.mono fun x hx => by
      rw [ev hX] at hx; exact hx.1).intervalIntegrable).sub
    intervalIntegrable_log').congr fun x hx => by
      rw [Set.uIoc_of_le hX] at hx; linarith [br hx.1]
private lemma bt {X : ℝ} (hX : 1 ≤ X) :
    |(∫ x in (0 : ℝ)..X, -log (1 - exp (-x))) - π ^ 2 / 6| ≤ 2 * exp (-X) := by
  have hX0 : 0 ≤ X := by linarith
  have htint : ∀ R : ℕ, (∫ x in (0 : ℝ)..X, (range R).sum
      fun r => exp (-(((r + 1 : ℕ) : ℝ) * x)) / ((r + 1 : ℕ) : ℝ)) =
      (range R).sum fun r =>
        1 / ((r + 1 : ℕ) : ℝ) ^ 2 - exp (-(((r + 1 : ℕ) : ℝ) * X)) / ((r + 1 : ℕ) : ℝ) ^ 2 := by
    intro R; rw [integral_finsetSum fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine d5 rfl fun r _ => ?_
    set a : ℝ := ((r + 1 : ℕ) : ℝ); have ha : a ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    rw [integral_eq_sub_of_hasDerivAt (f := fun t => -exp (-(a * t)) / a ^ 2) (fun x _ =>
      (((et x).const_mul a).neg.exp.neg.div_const (a ^ 2)).congr_deriv
        (by simp only [Pi.neg_apply, id]; field_simp))
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [eJ, neg_zero, fm]; ring
  have hlim : Tendsto (fun R : ℕ => ∫ x in (0 : ℝ)..X, (range R).sum
      fun r => exp (-(((r + 1 : ℕ) : ℝ) * x)) / ((r + 1 : ℕ) : ℝ))
      atTop (nhds (∫ x in (0 : ℝ)..X, -log (1 - exp (-x)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => -log (1 - exp (-x)))
      (ff fun _ => Continuous.aestronglyMeasurable (by fun_prop))
      (ff fun R => ?_) (bs hX0) ?_
    · refine ff fun x hx => ?_
      rw [Set.uIoc_of_le hX0] at hx; rw [ey (es fun _ _ => by positivity)]
      have hs := aT hx.1; exact hs.tsum_eq ▸ hs.summable.sum_le_tsum _ fun _ _ => by positivity
    · refine ff fun x hx => ?_
      rw [Set.uIoc_of_le hX0] at hx; exact (aT hx.1).tendsto_sum_nat
  have htail : Summable fun r : ℕ => exp (-(((r + 1 : ℕ) : ℝ) * X)) / ((r + 1 : ℕ) : ℝ) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun _ => d0
      (e5.mpr (neg_nonpos.mpr (by positivity))) (by positivity))
      aQ.summable
  have heq := tendsto_nhds_unique (hlim.congr htint) (aQ.sub htail.hasSum).tendsto_sum_nat
  rw [heq, sub_sub_cancel_left, gy, d6 (tsum_nonneg fun _ => by positivity)]
  refine dY (htail.tsum_le_tsum (g := fun r : ℕ => exp (-X) * (1 / ((r + 1 : ℕ) : ℝ) ^ 2))
    (fun r => ?_) (aQ.summable.mul_left _)) ?_
  · rw [mul_one_div]; refine d0 (ei.mpr ?_) (by positivity)
    have : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast fO r
    linarith [dX this hX0]
  · rw [tsum_mul_left, aQ.tsum_eq]
    have hpi : π ^ 2 / 6 ≤ 2 := by
      have hbd : ∀ R : ℕ, ((range (R + 1)).sum fun r => 1 / ((r + 1 : ℕ) : ℝ) ^ 2) ≤
          2 - 1 / ((R + 1 : ℕ) : ℝ) := fun R => by
        induction R with
        | zero => norm_num
        | succ k ih =>
          rw [fY]
          have : 1 / ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
            rw [div_sub_div _ _ (by positivity) (by positivity),
              eI (by positivity) (by positivity)]; push_cast; linarith
          linarith
      exact le_of_tendsto' (aQ.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) fun R =>
        dY (hbd R) (sub_le_self 2 (by positivity))
    linarith [dW hpi (d3 (-X)).le]
private lemma bu : Tendsto (fun N : ℕ => log (Nat.factorial N : ℝ) -
      (((N : ℝ) + 1 / 2) * log (N : ℝ) - (N : ℝ) + log (2 * π) / 2)) atTop (nhds 0) := by
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (fy.mpr f0).ne').sub_const (log (sqrt π))
  rw [sub_self] at h; refine h.congr' ?_
  filter_upwards [d1 1] with N hN
  have hNp : 0 < (N : ℝ) := ec.mpr hN
  have hfac : 0 < (Nat.factorial N : ℝ) := ec.mpr (Nat.factorial_pos N)
  have h2N : 0 < sqrt (2 * (N : ℝ)) := fy.mpr (by positivity)
  have hpw : 0 < ((N : ℝ) / exp 1) ^ N := fU (gG hNp (d3 1)) N
  rw [Stirling.stirlingSeq, gZ hfac.ne' (fr h2N hpw).ne', log_mul h2N.ne' hpw.ne',
    log_sqrt (by positivity), log_mul two_ne_zero hNp.ne', log_pow, gZ hNp.ne' (d3 1).ne',
    log_exp, log_sqrt f0.le, log_mul two_ne_zero f0.ne']
  ring
private lemma bv {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (A B : ℕ) (hA : 1 ≤ A)
    (hAε : 1 ≤ ((A - 1 : ℕ) : ℝ) * ε) :
    (Icc A B).sum (fun k => -log (1 - exp (-ε) ^ k)) ≤ 4 / ε * exp (-((A - 1 : ℕ) : ℝ) * ε) := by
  have hden : ε / 2 ≤ 1 - exp (-ε) := by
    have := bj hε.le; have := dW hε1.le hε.le; linarith
  refine dY (sum_le_sum (g := fun k => 2 * exp (-ε) ^ k) fun k hk =>
    bq (by positivity) ?_) ?_
  · rw [← ea]
    have : 1 ≤ (k : ℝ) * ε := dY hAε (dX (eA.mpr (by have := d2.mp hk; omega)) hε.le)
    exact dY (ei.mpr (by linarith)) bi
  · rw [← ed]
    refine dY (dW (aS (d3 _).le (d9.mpr (by linarith)) A B) eV.le) ?_
    have hqA : exp (-ε) ^ A ≤ exp (-((A - 1 : ℕ) : ℝ) * ε) := by
      rw [← ea]; refine ei.mpr ?_
      linarith [dX (eA.mpr (by omega : A - 1 ≤ A)) hε.le]
    refine dY (dW (fE (d3 _).le hqA (gm hε) hden) eV.le) (gh ?_)
    field_simp; ring
private lemma bw {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {N K : ℕ} (hN : 1 ≤ N)
    (hX1 : 1 ≤ (N : ℝ) * ε) (hK1 : 1 ≤ (K : ℝ) * ε) :
    |(Icc 1 K).sum (fun k => -log (1 - exp (-ε) ^ k)) - (π ^ 2 / (6 * ε) + log (ε / (2 * π)) / 2)| ≤
      |log (Nat.factorial N : ℝ) - (((N : ℝ) + 1 / 2) * log (N : ℝ) - (N : ℝ) + log (2 * π) / 2)| +
        ε / 16 + 8 / ε * exp (-(N : ℝ) * ε) + 4 / ε * exp (-(K : ℝ) * ε) := by
  set X : ℝ := (N : ℝ) * ε; have hdiff : |(Icc 1 K).sum (fun k => -log (1 - exp (-ε) ^ k)) -
      (Icc 1 N).sum (fun k => -log (1 - exp (-ε) ^ k))| ≤
      4 / ε * exp (-X) + 4 / ε * exp (-(K : ℝ) * ε) := by
    have hsub : ∀ a b : ℕ, a ≤ b → 1 ≤ (a : ℝ) * ε →
        |(Icc 1 b).sum (fun k => -log (1 - exp (-ε) ^ k)) -
          (Icc 1 a).sum (fun k => -log (1 - exp (-ε) ^ k))| ≤ 4 / ε * exp (-(a : ℝ) * ε) := by
      intro a b hab haε
      have hu : Icc 1 b = Icc 1 a ∪ Icc (a + 1) b := by ext k; simp only [d2, mem_union]; omega
      rw [hu, sum_union (disjoint_left.mpr fun _ h1 h2 => by
        have := d2.mp h1; have := d2.mp h2; omega), add_sub_cancel_left,
        d6 (es fun k hk => neg_nonneg.mpr <| log_nonpos
          (eE.mpr (eB (d3 _).le (e5.mpr (by linarith))))
          (by linarith [fU (d3 (-ε)) k]))]
      simpa using bv hε hε1 (a + 1) b (by omega) (by simpa using haε)
    by_cases hNK : N ≤ K
    · have := hsub N K hNK hX1; simp only [X, neg_mul] at this ⊢
      linarith [(show 0 ≤ 4 / ε * exp (-((K : ℝ) * ε)) by positivity)]
    · rw [f7]; have := hsub K N (by omega) hK1; simp only [X, neg_mul] at this ⊢
      linarith [(show 0 ≤ 4 / ε * exp (-((N : ℝ) * ε)) by positivity)]
  have hdec : (Icc 1 N).sum (fun k => -log (1 - exp (-ε) ^ k)) =
      (Icc 1 N).sum (fun k => bc ((k : ℝ) * ε)) - (N : ℝ) * log ε -
        log (Nat.factorial N : ℝ) := by
    have hpr : (Icc 1 N).prod id = Nat.factorial N := by
      clear hX1 hdiff hN; induction N with
      | zero => simp
      | succ m ih => rw [prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, id, e9]
    have hfac : (Icc 1 N).sum (fun k => log (k : ℝ)) = log (Nat.factorial N : ℝ) := by
      rw [← hpr, Nat.cast_prod, log_prod fun k hk =>
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (d2.mp hk).1)]; rfl
    have hcongr : (Icc 1 N).sum (fun k => -log (1 - exp (-ε) ^ k)) =
        (Icc 1 N).sum fun k => bc ((k : ℝ) * ε) - log ε - log (k : ℝ) :=
      d5 rfl fun k hk => by
        have hkp : 0 < (k : ℝ) := ec.mpr (d2.mp hk).1
        rw [← ea, show (k : ℝ) * -ε = -((k : ℝ) * ε) by ring,
          br (fr hkp hε), log_mul hkp.ne' hε.ne']; ring
    rw [hcongr, eu, eu, hfac, fH, fP, fL, fi]
  have htel : ∀ M : ℕ, 0 ≤ (∫ x in (0 : ℝ)..((M : ℝ) * ε), bc x) -
          (ε * (Icc 1 M).sum (fun k => bc ((k : ℝ) * ε)) - ε * bc ((M : ℝ) * ε) / 2) ∧
        (∫ x in (0 : ℝ)..((M : ℝ) * ε), bc x) -
          (ε * (Icc 1 M).sum (fun k => bc ((k : ℝ) * ε)) - ε * bc ((M : ℝ) * ε) / 2) ≤
          ε ^ 2 / 8 * (bd 0 - bd ((M : ℝ) * ε)) := fun M => by
    induction M with
    | zero => simp [bc]
    | succ m ih =>
      have hs := bp (d7 (ef m) hε.le) hε
      have ha : (m : ℝ) * ε + ε = ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring
      rw [ha] at hs; have hm0 : 0 ≤ (m : ℝ) * ε := by positivity
      have hle : (m : ℝ) * ε ≤ ((m + 1 : ℕ) : ℝ) * ε := by rw [← ha]; linarith
      have hadj := (integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (a := 0) (b := (m : ℝ) * ε) (c := ((m + 1 : ℕ) : ℝ) * ε)
        ((bh.mono fun x hx => (ev hm0 ▸ hx).1).intervalIntegrable)
        ((bh.mono fun x hx =>
          eS.mpr (dY hm0 (ev hle ▸ hx).1)).intervalIntegrable)).symm
      rw [hadj, sum_Icc_succ_top (by omega), gu]
      exact ⟨by linarith [ih.1, hs.1], by linarith [ih.2, hs.2]⟩
  have htrap : |(Icc 1 N).sum (fun k => bc ((k : ℝ) * ε)) -
      (1 / ε * (∫ x in (0 : ℝ)..X, bc x) + bc X / 2)| ≤ ε / 16 := by
    have hd : bd 0 - bd X ≤ 1 / 2 := by
      have : bd 0 = 1 / 2 := by simp [bd]
      linarith [(bm (by linarith : 0 ≤ X)).1]
    have hub : (∫ x in (0 : ℝ)..X, bc x) -
        (ε * (Icc 1 N).sum (fun k => bc ((k : ℝ) * ε)) - ε * bc X / 2) ≤ ε ^ 2 / 16 := by
      linarith [(htel N).2, dW hd (show 0 ≤ ε ^ 2 / 8 by positivity)]
    have h1 := d0 (htel N).1 hε.le; have h2 := d0 hub hε.le
    have hr : ((∫ x in (0 : ℝ)..X, bc x) - (ε * (Icc 1 N).sum (fun k => bc ((k : ℝ) * ε)) -
        ε * bc X / 2)) / ε = 1 / ε * (∫ x in (0 : ℝ)..X, bc x) + bc X / 2 -
        (Icc 1 N).sum fun k => bc ((k : ℝ) * ε) := by field_simp; ring
    rw [zero_div, hr] at h1; rw [hr, show ε ^ 2 / 16 / ε = ε / 16 by field_simp] at h2
    exact gj.mpr ⟨by linarith, by linarith⟩
  have hintX : (∫ x in (0 : ℝ)..X, bc x) =
      (∫ x in (0 : ℝ)..X, -log (1 - exp (-x))) + (X * log X - X) := by
    have hl : (∫ x in (0 : ℝ)..X, log x) = X * log X - X := by simp [integral_log]
    rw [← hl, ← integral_add (bs (by linarith)) intervalIntegrable_log']
    exact integral_congr_ae (ff fun x hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx; exact br hx.1)
  have herr : |1 / ε * ((∫ x in (0 : ℝ)..X, -log (1 - exp (-x))) - π ^ 2 / 6)| ≤
      2 / ε * exp (-X) := by
    rw [fs, eR (one_div_pos.mpr hε),
      show 2 / ε * exp (-X) = 1 / ε * (2 * exp (-X)) by ring]
    exact dW (bt hX1) (by positivity)
  have htX : |bc X / 2 - log X / 2| ≤ 2 / ε * exp (-X) := by
    have heX : exp (-X) ≤ 1 / 2 := dY (ei.mpr (by linarith)) bi
    have hnn : 0 ≤ -log (1 - exp (-X)) :=
      neg_nonneg.mpr (log_nonpos (by linarith) (by linarith [d3 (-X)]))
    rw [br (by linarith), show (-log (1 - exp (-X)) + log X) / 2 -
      log X / 2 = -log (1 - exp (-X)) / 2 by ring, d6 ((fh hnn zero_le_two))]
    refine dY (by linarith [bq (d3 _).le heX] : _ ≤ exp (-X)) ?_
    exact fa (d3 _).le (by rw [one_le_div hε]; linarith)
  have hNp : 0 < (N : ℝ) := ec.mpr hN
  have halg : 1 / ε * (π ^ 2 / 6 + (X * log X - X)) + log X / 2 - (N : ℝ) * log ε -
      (((N : ℝ) + 1 / 2) * log (N : ℝ) - (N : ℝ) + log (2 * π) / 2) =
      π ^ 2 / (6 * ε) + log (ε / (2 * π)) / 2 := by
    simp only [X]; rw [log_mul hNp.ne' hε.ne', gZ hε.ne' (by positivity)]; field_simp; ring
  rw [← halg]; rw [hdec] at hdiff; rw [hintX] at htrap
  set S1 := (Icc 1 K).sum fun k => -log (1 - exp (-ε) ^ k)
  set S2 := (Icc 1 N).sum fun k => bc ((k : ℝ) * ε)
  set I0 := ∫ x in (0 : ℝ)..X, -log (1 - exp (-x))
  set G := ((N : ℝ) + 1 / 2) * log (N : ℝ) - (N : ℝ) + log (2 * π) / 2
  have hid : S1 - (1 / ε * (π ^ 2 / 6 + (X * log X - X)) + log X / 2 - (N : ℝ) * log ε - G) =
      (S1 - (S2 - (N : ℝ) * log ε - log (Nat.factorial N : ℝ))) +
        (S2 - (1 / ε * (I0 + (X * log X - X)) + bc X / 2)) +
        1 / ε * (I0 - π ^ 2 / 6) + (bc X / 2 - log X / 2) +
        (G - log (Nat.factorial N : ℝ)) := by ring
  rw [hid]; set A := S1 - (S2 - (N : ℝ) * log ε - log (Nat.factorial N : ℝ))
  set B := S2 - (1 / ε * (I0 + (X * log X - X)) + bc X / 2)
  set C := 1 / ε * (I0 - π ^ 2 / 6); set D := bc X / 2 - log X / 2
  have := e7 (A + B + C + D) (G - log (Nat.factorial N : ℝ)); rw [f7 G] at this
  have := e7 (A + B + C) D; have := e7 (A + B) C; have := e7 A B
  have : 4 / ε * exp (-X) + 2 / ε * exp (-X) + 2 / ε * exp (-X) = 8 / ε * exp (-(N : ℝ) * ε) := by
    simp only [X, neg_mul]; ring
  linarith
private lemma bx (K : ℕ → ℕ)
    (hK : ∀ᶠ n in atTop, n ≤ K n) :
    Tendsto (fun n : ℕ =>
      (Icc 1 (K n)).sum (fun k => -log (1 - exp (-saddleScale n) ^ k)) -
        (π ^ 2 / (6 * saddleScale n) + log (saddleScale n / (2 * π)) / 2))
      atTop (nhds 0) := by
  have hsq_top : Tendsto sqrt atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x => (fN x).symm
  have hε0 : Tendsto saddleScale atTop (nhds 0) := fo.div_atTop <| hsq_top.comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6) en)
  have hεp : ∀ᶠ n in atTop, 0 < saddleScale n := by
    filter_upwards [d1 1] with n hn
    exact gG f0 (fy.mpr (by positivity))
  have hεi : Tendsto (fun n => (saddleScale n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε0 hεp)
  have hrp : ∀ {a : ℝ}, 0 < a → Tendsto (fun n => saddleScale n ^ (-a)) atTop atTop :=
    fun ha => ((tendsto_rpow_atTop ha).comp hεi).congr' (by
      filter_upwards [hεp] with n (hn : 0 < saddleScale n)
      simp only [Function.comp_apply, gd hn.le, inv_rpow hn.le])
  have hinv : Tendsto (fun n => saddleScale n ^ (-(1 / 2 : ℝ))) atTop atTop := hrp (by norm_num)
  set Nf : ℕ → ℕ := fun n => Nat.floor (saddleScale n ^ (-(3 / 2 : ℝ)))
  have hNf : Tendsto Nf atTop atTop := tendsto_nat_floor_atTop.comp (hrp (by norm_num))
  have htN : Tendsto (fun n => 8 / saddleScale n * exp (-(Nf n : ℝ) * saddleScale n))
      atTop (nhds 0) := by
    have hd : Tendsto (fun y : ℝ => 8 * y ^ 2 * exp (-(y / 2))) atTop (nhds 0) := by
      have hm := ((eF 2).comp (tendsto_id.atTop_div_const eV)).const_mul 32
      rw [eJ] at hm; exact hm.congr fun y => by simp only [Function.comp_apply, id]; ring
    refine eb ?_ (hd.comp hinv)
    filter_upwards [hεp, hinv.eventually_ge_atTop 2] with n hε hy2
    set ε := saddleScale n; set y := ε ^ (-(1 / 2 : ℝ)); have hy2e : y ^ 2 = 1 / ε := by
      rw [← eW, ← fC hε.le]; norm_num [gw, one_div]
    have hy3e : ε ^ (-(3 / 2 : ℝ)) = y ^ 3 := by rw [← eW, ← fC hε.le]; norm_num
    have hεe : ε = 1 / y ^ 2 := by rw [hy2e, one_div_one_div]
    have hεy : ε ≤ y / 2 := by
      rw [hεe, eI (by positivity) eV]
      linarith [d4 eV.le hy2 3]
    have hNε : y / 2 ≤ (Nf n : ℝ) * ε := by
      have h1 := dX
        (by rw [← hy3e]; linarith [eN (ε ^ (-(3 / 2 : ℝ)))] : y ^ 3 - 1 ≤ Nf n) hε.le
      have h2 : (y ^ 3 - 1) * ε = y - ε := by rw [hεe]; field_simp
      linarith
    rw [ey (by positivity)]
    change 8 / ε * exp (-(Nf n : ℝ) * ε) ≤ 8 * y ^ 2 * exp (-(y / 2))
    rw [hy2e, show 8 * (1 / ε) = 8 / ε by ring]
    exact dW (ei.mpr (by linarith)) (by positivity)
  have htK : Tendsto (fun n => 4 / saddleScale n * exp (-(n : ℝ) * saddleScale n))
      atTop (nhds 0) := by
    set c := π / sqrt 6; have hc : 0 < c := by positivity
    have hm := (((eF 1).comp (Tendsto.const_mul_atTop hc tendsto_id)).const_mul (4 / c ^ 2)).comp
      (hsq_top.comp en)
    rw [eJ] at hm; refine hm.congr' ?_
    filter_upwards [d1 1] with n hn
    have hnp : 0 < (n : ℝ) := ec.mpr hn; have hsn := (fy.mpr hnp).ne'; have hc' := hc.ne'
    simp only [Function.comp_apply, id, gN, saddleScale, c]; rw [gQ (show (0 : ℝ) ≤ 6 by norm_num)]
    have hpi := f0.ne'; have hs6 : sqrt 6 ≠ 0 := (fy.mpr (by norm_num)).ne'
    have h1 : 4 / (π / sqrt 6) ^ 2 * (π / sqrt 6 * sqrt n) =
        4 / (π / (sqrt 6 * sqrt n)) := by field_simp
    have h2 : -(π / sqrt 6 * sqrt n) = -(n : ℝ) * (π / (sqrt 6 * sqrt n)) := by
      field_simp; rw [fT hnp.le]
    rw [← ez, h1, h2]
  have hst := (bu.comp hNf).norm; have hmaj := ((hst.add (hε0.const_mul (1 / 16))).add htN).add htK
  simp only [eJ, e6, norm_zero] at hmaj; refine eb ?_ hmaj
  filter_upwards [hK, d1 10, hεp, hε0.eventually (gt_mem_nhds (gE : (0 : ℝ) < 1)),
    hinv.eventually_ge_atTop 2, hNf.eventually_ge_atTop 1] with n hnK hn10 hε hε1 hy2 hN1
  have hX1 : 1 ≤ (Nf n : ℝ) * saddleScale n := by
    set ε := saddleScale n; set y := ε ^ (-(1 / 2 : ℝ)); have hεe : ε = 1 / y ^ 2 := by
      rw [one_div, ← inv_pow, ← gw, ← fC hε.le, ← eW, ← fC hε.le]; norm_num
    have hy3 : ε ^ (-(3 / 2 : ℝ)) = y ^ 3 := by rw [← eW, ← fC hε.le]; norm_num
    have h1 := dX (by rw [← hy3]; linarith [eN (ε ^ (-(3 / 2 : ℝ)))] : y ^ 3 - 1 ≤ Nf n) hε.le
    have h2 : (y ^ 3 - 1) * ε = y - 1 / y ^ 2 := by rw [hεe]; field_simp
    have h3 : 1 / y ^ 2 ≤ 1 := div_le_one_of_le₀ (by linarith [d4 eV.le hy2 2]) (by positivity)
    linarith
  have hnε : 1 ≤ (n : ℝ) * saddleScale n := by
    have h10 : (10 : ℝ) ≤ n := by exact_mod_cast hn10
    rw [saddleScale, ← gA, one_le_div (fy.mpr (by positivity)),
      ← gY (by positivity : 0 ≤ (n : ℝ) * π)]
    refine fZ ?_; rw [sq]
    have h1 : 20 ≤ (n : ℝ) * π := by
      linarith [em h10 two_le_pi zero_le_two (by positivity : 0 ≤ (n : ℝ))]
    linarith [dW h1 (by positivity : 0 ≤ (n : ℝ) * π), dW two_le_pi (by positivity : 0 ≤ (n : ℝ))]
  have hK1 : 1 ≤ (K n : ℝ) * saddleScale n := dY hnε (dX (eA.mpr hnK) hε.le)
  have hKe : 4 / saddleScale n * exp (-(K n : ℝ) * saddleScale n) ≤
      4 / saddleScale n * exp (-(n : ℝ) * saddleScale n) :=
    dW (ei.mpr <| by
      linarith [dX (eA.mpr hnK) hε.le]) (by positivity)
  have hb := bw hε hε1 hN1 hX1 hK1; simp only [Function.comp_apply, fl] at hb ⊢; linarith
private noncomputable def bz (x : ℝ) : ℝ := if x = 0 then 1 else x / (exp x - 1)
private noncomputable def bA (x : ℝ) : ℝ := if x = 0 then 1 else x ^ 2 * exp x / (exp x - 1) ^ 2
private lemma bB : AntitoneOn bz (Set.Ici 0) := by
  refine bl (gq (convex_Ioi 0) ?_ ?_ ?_) fun b hb => by
    simp only [bz, ↓reduceIte, if_neg hb.ne']
    exact (div_le_one (eK.mpr (one_lt_exp_iff.mpr hb))).mpr (by linarith [eg b])
  · refine ContinuousOn.congr (f := fun x => x / (exp x - 1)) ?_ fun x hx => if_neg (ne_of_gt hx)
    exact fM.div (continuous_exp.continuousOn.sub fp)
      fun x hx => ne_of_gt (eK.mpr (one_lt_exp_iff.mpr hx))
  · intro x hx
    have hxp : 0 < x := by rwa [interior_Ioi] at hx
    exact ((differentiableAt_id.div (differentiableAt_exp.sub (differentiableAt_const 1))
      (eK.mpr (one_lt_exp_iff.mpr hxp)).ne').congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hxp] with t (ht : 0 < t)
        exact if_neg ht.ne')).differentiableWithinAt
  · intro x hx
    have hxp : 0 < x := by rwa [interior_Ioi] at hx
    have hep : 0 < exp x - 1 := eK.mpr (one_lt_exp_iff.mpr hxp)
    have hd : HasDerivAt bz ((1 * (exp x - 1) - x * exp x) / (exp x - 1) ^ 2) x :=
      HasDerivAt.congr_of_eventuallyEq ((et x).div ((ft x).sub_const 1) hep.ne')
        (by filter_upwards [Ioi_mem_nhds hxp] with t (ht : 0 < t); simp [bz, ht.ne'])
    rw [hd.deriv]; refine div_nonpos_of_nonpos_of_nonneg ?_ (ew _)
    have hm := dX (eg (-x)) (d3 x).le; rw [add_mul, eY, ← eP, fJ, fm] at hm; linarith
private lemma bC : AntitoneOn bA (Set.Ici 0) := by
  refine bl (gq (convex_Ioi 0) ?_ ?_ ?_) fun b hb => by
    simp only [bA, ↓reduceIte, if_neg hb.ne']
    exact (div_le_one (fU (eK.mpr (one_lt_exp_iff.mpr hb)) 2)).mpr (bk hb.le)
  · refine ContinuousOn.congr (f := fun x => x ^ 2 * exp x / (exp x - 1) ^ 2) ?_
      fun x hx => if_neg (ne_of_gt hx)
    exact ((continuousOn_pow 2).mul continuous_exp.continuousOn).div
      ((continuous_exp.continuousOn.sub fp).pow 2)
      fun x hx => gg 2 (ne_of_gt (eK.mpr (one_lt_exp_iff.mpr hx)))
  · intro x hx
    have hxp : 0 < x := by rwa [interior_Ioi] at hx
    exact ((((differentiableAt_pow 2).mul differentiableAt_exp).div
      ((differentiableAt_exp.sub (differentiableAt_const 1)).pow 2)
      (gg 2 (eK.mpr (one_lt_exp_iff.mpr hxp)).ne')).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hxp] with t (ht : 0 < t)
        exact if_neg ht.ne')).differentiableWithinAt
  · intro x hx; rw [interior_Ioi] at hx
    have hxp : 0 < x := hx; have hep : 0 < exp x - 1 := eK.mpr (one_lt_exp_iff.mpr hxp)
    have hd : HasDerivAt bA (x * exp x * ((2 - x) * exp x - (2 + x)) / (exp x - 1) ^ 3) x :=
      (HasDerivAt.congr_of_eventuallyEq (((eX 2 x).mul (ft x)).div
        (((ft x).sub_const 1).pow 2) (gg 2 hep.ne')) (by
          filter_upwards [lt_mem_nhds hxp] with t (ht : 0 < t)
          simp [bA, ht.ne'])).congr_deriv
        (by have := hep.ne'
            simp only [Nat.cast_ofNat, Nat.add_one_sub_one, gN, Pi.mul_apply, Pi.pow_apply]
            field_simp; ring)
    rw [hd.deriv]; refine div_nonpos_of_nonpos_of_nonneg (gJ (by positivity) ?_) (eL hep.le 3)
    have htb := (bm hxp.le).2; simp only [bd, if_neg hxp.ne'] at htb
    rw [div_sub_div _ _ hxp.ne' hep.ne', eI (fr hxp hep) eV] at htb; linarith
private lemma bD {g : ℝ → ℝ} (ha : AntitoneOn g (Set.Ici 0))
    (hnn : ∀ x, 0 ≤ x → 0 ≤ g x) (hg0 : g 0 = 1) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    |ε * (Icc 1 K).sum (fun k => g ((k : ℝ) * ε)) - ∫ x in (0 : ℝ)..((K : ℝ) * ε), g x| ≤ ε := by
  have hint : ∀ {a b}, 0 ≤ a → a ≤ b → IntervalIntegrable g MeasureTheory.volume a b :=
    fun hu huv => (ha.mono fun x hx => by
      rw [ev huv] at hx; exact dY hu hx.1).intervalIntegrable
  have hstep : ∀ k ∈ Icc 1 K,
      ε * g ((k : ℝ) * ε) ≤ (∫ x in (((k - 1 : ℕ) : ℝ) * ε)..((k : ℝ) * ε), g x) ∧
        (∫ x in (((k - 1 : ℕ) : ℝ) * ε)..((k : ℝ) * ε), g x) ≤ ε * g (((k - 1 : ℕ) : ℝ) * ε) := by
    intro k hk; have hk1 := (d2.mp hk).1
    have hle : ((k - 1 : ℕ) : ℝ) * ε ≤ (k : ℝ) * ε := dX (eA.mpr (by omega)) hε.le
    have hlen : (k : ℝ) * ε - ((k - 1 : ℕ) : ℝ) * ε = ε := by rw [f8 hk1]; push_cast; ring
    refine ⟨?_, ?_⟩
    · simpa [integral_const, smul_eq_mul, hlen] using fk hle
        eQ (hint (by positivity) hle) fun x hx =>
          ha (eS.mpr (dY (by positivity) hx.1)) (eS.mpr (by positivity)) hx.2
    · simpa [integral_const, smul_eq_mul, hlen] using fk hle
        (hint (by positivity) hle) eQ fun x hx =>
          ha (eS.mpr (by positivity)) (eS.mpr (dY (by positivity) hx.1)) hx.1
  have hsum : ((Icc 1 K).sum fun k => ∫ x in (((k - 1 : ℕ) : ℝ) * ε)..((k : ℝ) * ε), g x) =
      ∫ x in (0 : ℝ)..((K : ℝ) * ε), g x := by
    clear hstep; induction K with
    | zero => simp
    | succ m ih =>
      rw [sum_Icc_succ_top (by omega), ih, fL]
      exact er (hint le_rfl (by positivity)) (hint (by positivity) (dX (eA.mpr (by omega)) hε.le))
  have hsh : ((Icc 1 K).sum fun k => ε * g (((k - 1 : ℕ) : ℝ) * ε)) ≤
      ε + ε * (Icc 1 K).sum fun k => g ((k : ℝ) * ε) := by
    rcases K with _ | m
    · simp [hε.le]
    · have htel : ((Icc 1 (m + 1)).sum fun k => ε * g (((k - 1 : ℕ) : ℝ) * ε)) =
          ε * g 0 + (Icc 1 m).sum fun k => ε * g ((k : ℝ) * ε) := by
        clear hstep hsum; induction m with
        | zero => simp
        | succ t ih =>
          rw [sum_Icc_succ_top (Nat.le_add_left 1 (t + 1)), ih,
            sum_Icc_succ_top (Nat.le_add_left 1 t), fL, add_assoc]
      rw [htel, hg0, eO, sum_Icc_succ_top (Nat.le_add_left 1 m), gu, ed]
      linarith [d7 hε.le (hnn (((m + 1 : ℕ) : ℝ) * ε) (by positivity))]
  have hb1 := ee fun k hk => (hstep k hk).1; have hb2 := ee fun k hk => (hstep k hk).2
  rw [← ed, hsum] at hb1; rw [hsum] at hb2; exact gj.mpr ⟨by linarith, by linarith⟩
private lemma bE {f : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y)
    (hi : IntervalIntegrable f MeasureTheory.volume 0 Y) :
    Tendsto (fun δ => ∫ x in δ..Y, f x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x in (0 : ℝ)..Y, f x)) := by
  have hio : MeasureTheory.IntegrableOn f (Set.uIcc Y 0) MeasureTheory.volume := by
    rw [Set.uIcc_comm, ev hY.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hY.le).mp hi
  have ht := (continuousOn_primitive_interval hio 0 Set.right_mem_uIcc).tendsto.mono_left
    (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioo 0 Y) => Set.mem_uIcc.mpr (Or.inr ⟨hx.1.le, hx.2.le⟩))
  rw [← Set.Ioi_inter_Iio, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Iio_mem_nhds hY))] at ht
  simpa [integral_symm Y] using ht.neg
private lemma bF {Y : ℝ} (hY : 2 ≤ Y) :
    |(∫ x in (0 : ℝ)..Y, bz x) - π ^ 2 / 6| ≤ 4 * (Y + 1) * exp (-Y) ∧
      |(∫ x in (0 : ℝ)..Y, bA x) - π ^ 2 / 3| ≤ 16 * (Y ^ 2 + 2) * exp (-Y) := by
  have hY0 : 0 < Y := by linarith
  have hi1 : IntervalIntegrable bz MeasureTheory.volume 0 Y :=
    (bB.mono fun x hx => by
      rw [ev hY0.le] at hx; exact hx.1).intervalIntegrable
  have hi2 : IntervalIntegrable bA MeasureTheory.volume 0 Y :=
    (bC.mono fun x hx => by
      rw [ev hY0.le] at hx; exact hx.1).intervalIntegrable
  have hibp1 : (∫ x in (0 : ℝ)..Y, bz x) =
      Y * log (1 - exp (-Y)) + ∫ x in (0 : ℝ)..Y, -log (1 - exp (-x)) := by
    have hδ0 : Tendsto (fun δ : ℝ => δ * log (1 - exp (-δ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun δ : ℝ => δ * bc δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : ContinuousWithinAt (fun δ : ℝ => δ * bc δ) (Set.Ici 0) 0 :=
          continuousWithinAt_id.mul (bh 0 (eS.mpr le_rfl))
        simpa [bc] using (hc.mono Set.Ioi_subset_Ici_self).tendsto
      have h2 : Tendsto (fun δ : ℝ => δ * log δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using (h2.sub h1).congr' (by
        filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        linarith [congr_arg (δ * ·) (br hδ)])
    have hrhs := ((tendsto_const_nhds (x := Y * log (1 - exp (-Y)))).sub hδ0).add
      (bE hY0 (bs hY0.le))
    rw [sub_zero] at hrhs; refine tendsto_nhds_unique (bE hY0 hi1) (hrhs.congr' ?_)
    filter_upwards [inter_mem_nhdsWithin _ (gt_mem_nhds hY0)] with δ ⟨hδ, hδY⟩
    have hil : IntervalIntegrable (fun x => log (1 - exp (-x))) MeasureTheory.volume δ Y :=
      (ContinuousOn.log (fp.sub
        (continuous_exp.comp continuous_neg).continuousOn) fun x hx => by
          rw [ev hδY.le] at hx; have hxp : 0 < x := fD hδ hx.1
          exact (eK.mpr (d9.mpr (neg_lt_zero.mpr hxp))).ne').intervalIntegrable
    have hif : IntervalIntegrable bz MeasureTheory.volume δ Y :=
      (bB.mono fun x hx => by
        rw [ev hδY.le] at hx; exact dY hδ.le hx.1).intervalIntegrable
    have h0 := integral_eq_sub_of_hasDerivAt (f := fun t => t * log (1 - exp (-t)))
      (f' := fun x => log (1 - exp (-x)) + bz x) (fun x hx => by
        rw [ev hδY.le] at hx; have hxp : 0 < x := fD hδ hx.1
        have h1s : 0 < 1 - exp (-x) := eK.mpr (d9.mpr (neg_lt_zero.mpr hxp))
        refine ((et x).mul (((f5 x).exp.const_sub 1).log h1s.ne')).congr_deriv ?_
        simp only [bz, if_neg hxp.ne', gx, fg]
        have := (eK.mpr (one_lt_exp_iff.mpr hxp)).ne'; have := (d3 x).ne'
        have := h1s.ne'; simp only [id]; field_simp) (hil.add hif)
    rw [integral_add hil hif] at h0; rw [integral_neg]; linarith
  have hb1 : |(∫ x in (0 : ℝ)..Y, bz x) - π ^ 2 / 6| ≤ 4 * (Y + 1) * exp (-Y) := by
    rw [hibp1, add_sub_assoc]; have heY : exp (-Y) ≤ 1 / 2 := dY (ei.mpr (by linarith)) bi
    have hnn : 0 ≤ -log (1 - exp (-Y)) :=
      neg_nonneg.mpr (log_nonpos (by linarith) (by linarith [d3 (-Y)]))
    have hly : |Y * log (1 - exp (-Y))| ≤ 2 * Y * exp (-Y) := by
      rw [fs, eR hY0, ← gy (log _), d6 hnn, ez]; linarith [dW (bq (d3 _).le heY) hY0.le]
    linarith [e7 (Y * log (1 - exp (-Y))) ((∫ x in (0 : ℝ)..Y, -log (1 - exp (-x))) - π ^ 2 / 6),
      bt (show 1 ≤ Y by linarith),
      d7 hY0.le (d3 (-Y)).le, (d3 (-Y)).le]
  refine ⟨hb1, ?_⟩
  set F : ℝ → ℝ := fun t => if t = 0 then 0 else -(t ^ 2) / (exp t - 1)
  have hFc : ContinuousOn F (Set.Icc 0 Y) := fun x hx => by
    by_cases hx0 : x = 0
    · subst hx0; rw [ContinuousWithinAt]; simp only [F, ↓reduceIte]
      refine eb ?_ (by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with t ht
      by_cases ht0 : t = 0
      · simp [ht0]
      · have htp := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hep := eK.mpr (one_lt_exp_iff.mpr htp)
        simp only [if_neg ht0, fl, abs_div, gy, abs_pow, eR htp, eR hep]; rw [fd hep, sq]
        exact dW (by linarith [eg t]) htp.le
    · have hxp := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      exact (((continuousAt_id.pow 2).neg.div (continuous_exp.continuousAt.sub continuousAt_const)
        (eK.mpr (one_lt_exp_iff.mpr hxp)).ne').congr (by
          filter_upwards [lt_mem_nhds hxp] with t ht
          exact (if_neg (ne_of_gt ht)).symm)).continuousWithinAt
  have h0 := integral_eq_sub_of_hasDerivAt_of_le hY0.le hFc (fun x hx => by
    have hep := eK.mpr (one_lt_exp_iff.mpr hx.1)
    refine (HasDerivAt.congr_of_eventuallyEq
      ((eX 2 x).neg.div ((ft x).sub_const 1) hep.ne') (by
        filter_upwards [lt_mem_nhds hx.1] with t (ht : 0 < t)
        simp [F, ht.ne'])).congr_deriv ?_
    simp only [bz, bA, if_neg hx.1.ne', Pi.neg_apply]; have := hep.ne'; field_simp; ring)
    (hi2.sub (hi1.const_mul 2))
  rw [f4 hi2 (hi1.const_mul 2), fW] at h0
  simp only [F, if_neg hY0.ne', ↓reduceIte, sub_zero, neg_div] at h0
  have hibp2 : (∫ x in (0 : ℝ)..Y, bA x) - π ^ 2 / 3 =
      -(Y ^ 2 / (exp Y - 1)) + 2 * ((∫ x in (0 : ℝ)..Y, bz x) - π ^ 2 / 6) := by linarith
  have hbdy : Y ^ 2 / (exp Y - 1) ≤ 2 * Y ^ 2 * exp (-Y) := by
    have : exp Y / 2 ≤ exp Y - 1 := by linarith [eg Y]
    refine dY (fQ (ew Y) (by positivity) this) (gh ?_)
    rw [gx]; field_simp
  have htri := e7 (-(Y ^ 2 / (exp Y - 1))) (2 * ((∫ x in (0 : ℝ)..Y, bz x) - π ^ 2 / 6))
  rw [← hibp2, gy, d6 (fh (ew Y)
    (eK.mpr (one_lt_exp_iff.mpr hY0)).le), fs, eR (eV : (0 : ℝ) < 2)] at htri
  linarith [dX (by linarith [ew (Y - 1)] : Y ≤ Y ^ 2 + 1)
    (d3 (-Y)).le, d7 (ew Y) (d3 (-Y)).le, (d3 (-Y)).le]
private lemma bG {ε : ℝ} (hε : 0 < ε) (K : ℕ) : ((Icc 1 K).sum fun k =>
      (k : ℝ) ^ 3 * exp (-ε) ^ k * (1 + exp (-ε) ^ k) / (1 - exp (-ε) ^ k) ^ 3) ≤
      1000 / ε ^ 4 := by
  have hpt : ∀ k ∈ Icc 1 K,
      (k : ℝ) ^ 3 * exp (-ε) ^ k * (1 + exp (-ε) ^ k) / (1 - exp (-ε) ^ k) ^ 3 ≤
        240 / ε ^ 3 * exp (-(ε / 4)) ^ k := by
    intro k hk; set x := (k : ℝ) * ε; have hxp : 0 < x := fr (ec.mpr (d2.mp hk).1) hε
    have hqk : exp (-ε) ^ k = exp (-x) := by rw [← ea]; congr 1; simp only [x]; ring
    have h1q : 1 + exp (-x) ≤ 2 := by linarith [d9.mpr (neg_lt_zero.mpr hxp)]
    have hfx : x ^ 3 * exp (-x) * (1 + exp (-x)) / (1 - exp (-x)) ^ 3 ≤ 240 * exp (-(x / 4)) := by
      by_cases hx1 : x ≤ 1
      · have hlo : x * exp (-x) ≤ 1 - exp (-x) := by
          have := dX (eg x) (d3 (-x)).le; rw [add_mul, eY, ← eP, f6, fm] at this; linarith
        have h34 : exp (3 / 4) ≤ 4 := by
          have := dX (eg (-(3 / 4 : ℝ))) (d3 (3 / 4)).le; rw [← eP, fJ, fm] at this; linarith
        have he : exp (9 * x / 4) ≤ 64 :=
          dY (ei.mpr (by linarith : 9 * x / 4 ≤ 9 / 4)) <| by
            rw [show (9 / 4 : ℝ) = (3 : ℕ) * (3 / 4 : ℝ) by norm_num, ea]
            exact dY (d4 (d3 _).le h34 3) (by norm_num)
        refine dY (fE (by positivity) (dW h1q (by positivity)) (by positivity)
          (d4 (by positivity) hlo 3)) ?_
        have hrew : x ^ 3 * exp (-x) * 2 / (x * exp (-x)) ^ 3 =
            2 * exp (9 * x / 4) * exp (-(x / 4)) := by
          have hex : 2 * exp (9 * x / 4) * exp (-(x / 4)) = 2 * (exp x * exp x) := by
            rw [ez, ← eP, ← eP]; congr 2; ring
          rw [hex, f3, gx]; have := hxp.ne'; have := (d3 x).ne'; field_simp; simp only [x, f3]
        rw [hrew]
        exact dY (by linarith [dX he (d3 (-(x / 4))).le] :
          2 * exp (9 * x / 4) * exp (-(x / 4)) ≤ 128 * exp (-(x / 4)))
          (dX (by norm_num) (d3 _).le)
      · have h1s : 1 / 2 ≤ 1 - exp (-x) := by
          linarith [ei.mpr (show -x ≤ -1 by linarith), bi]
        have hs := sum_le_exp_of_nonneg (by linarith : 0 ≤ 3 * x / 4) 4
        simp only [fY, sum_range_zero, Nat.factorial, fB] at hs; norm_num at hs
        have hcub : x ^ 3 * exp (-(3 * x / 4)) ≤ 15 := by
          have h1 : x ^ 3 ≤ 15 * exp (3 * x / 4) := by
            have : (3 * x / 4) ^ 3 / 6 = 9 / 128 * x ^ 3 := by ring
            linarith [hxp.le, ew x, eL hxp.le 3]
          have hm := dX h1 (d3 (-(3 * x / 4))).le; rwa [ez, ← eP, f6, fm, eO] at hm
        refine dY (fE (by positivity) (dW h1q (by positivity)) (by norm_num)
          (d4 (by norm_num) h1s 3)) ?_
        have hrew : x ^ 3 * exp (-x) * 2 / (1 / 2 : ℝ) ^ 3 =
            16 * (x ^ 3 * exp (-(3 * x / 4))) * exp (-(x / 4)) := by
          have hex : exp (-(3 * x / 4)) * exp (-(x / 4)) = exp (-x) := by
            rw [← eP]; congr 1; ring
          linear_combination 16 * x ^ 3 * hex.symm
        rw [hrew]; linarith [dX hcub (d3 (-(x / 4))).le]
    rw [hqk, ← ea, show (k : ℝ) * -(ε / 4) = -(x / 4) by simp only [x]; ring,
      show (k : ℝ) ^ 3 * exp (-x) * (1 + exp (-x)) /
        (1 - exp (-x)) ^ 3 = 1 / ε ^ 3 * (x ^ 3 * exp (-x) * (1 + exp (-x)) /
        (1 - exp (-x)) ^ 3) by simp only [x]; field_simp, show 240 / ε ^ 3 * exp (-(x / 4)) =
        1 / ε ^ 3 * (240 * exp (-(x / 4))) by ring]
    exact dW hfx (by positivity)
  refine dY (ee hpt) ?_
  rw [← ed]; have hgs : ((Icc 1 K).sum fun k => exp (-(ε / 4)) ^ k) ≤ 4 / ε := by
    refine dY (aS (d3 _).le (d9.mpr (neg_lt_zero.mpr (by linarith))) 1 K) ?_
    rw [gN, aU (by linarith : 0 < ε / 4)]
    have h4 : 1 / (ε / 4) = 4 / ε := by field_simp
    rw [← h4]; exact eD (by linarith) (by linarith [eg (ε / 4)])
  refine dY (dW hgs (by positivity)) ?_
  rw [show 240 / ε ^ 3 * (4 / ε) = 960 / ε ^ 4 by ring]
  exact d0 (by norm_num) (by positivity)
private lemma bH {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (K : ℕ) (hKε : 2 ≤ (K : ℝ) * ε) :
    let q : ℝ := exp (-ε)
    |((Icc 1 K).sum fun k => (k : ℝ) * q ^ k / (1 - q ^ k)) - π ^ 2 / (6 * ε ^ 2)| ≤
      2 / ε + 8 / ε ^ 2 * ((K : ℝ) * ε + 1) * exp (-((K : ℝ) * ε)) ∧
    |((Icc 1 K).sum fun k => (k : ℝ) ^ 2 * q ^ k / (1 - q ^ k) ^ 2) - π ^ 2 / (3 * ε ^ 3)| ≤
      2 / ε ^ 2 + 16 / ε ^ 3 * (((K : ℝ) * ε) ^ 2 + 2) * exp (-((K : ℝ) * ε)) ∧
    ((Icc 1 K).sum fun k =>
        (k : ℝ) ^ 3 * q ^ k * (1 + q ^ k) / (1 - q ^ k) ^ 3) ≤
      1000 / ε ^ 4 := by
  have _ := hε1; intro q; set Y := (K : ℝ) * ε; rcases bF hKε with ⟨hi1, hi2⟩
  refine ⟨?_, ?_, bG hε0 K⟩
  · have hrew : ((Icc 1 K).sum fun k => (k : ℝ) * q ^ k / (1 - q ^ k)) =
        1 / ε * (Icc 1 K).sum fun k => bz ((k : ℝ) * ε) := by
      rw [ed]; refine d5 rfl fun k hk => ?_
      have hkε : 0 < (k : ℝ) * ε := fr (ec.mpr (d2.mp hk).1) hε0
      have hqk : q ^ k = exp (-((k : ℝ) * ε)) := by simp only [q, ← ea]; congr 1; ring
      rw [hqk, gA, aU hkε]; simp only [bz, if_neg hkε.ne']; field_simp
    have hr := bD bB (fun x hx => by
      by_cases h0 : x = 0
      · simp [bz, h0]
      · simp only [bz, if_neg h0]
        exact fh hx (eK.mpr (one_lt_exp_iff.mpr (lt_of_le_of_ne hx (Ne.symm h0)))).le)
      (if_pos rfl) hε0 K
    have htri : |ε * (Icc 1 K).sum (fun k => bz ((k : ℝ) * ε)) - π ^ 2 / 6| ≤
        ε + 4 * (Y + 1) * exp (-Y) := by
      have := e7 (ε * (Icc 1 K).sum (fun k => bz ((k : ℝ) * ε)) - ∫ x in (0 : ℝ)..Y, bz x)
        ((∫ x in (0 : ℝ)..Y, bz x) - π ^ 2 / 6)
      rw [sub_add_sub_cancel] at this; linarith
    have hsc : |1 / ε * (Icc 1 K).sum (fun k => bz ((k : ℝ) * ε)) - π ^ 2 / (6 * ε ^ 2)| =
        1 / ε ^ 2 * |ε * (Icc 1 K).sum (fun k => bz ((k : ℝ) * ε)) - π ^ 2 / 6| := by
      rw [← eR (show 0 < 1 / ε ^ 2 by positivity), ← fs]; congr 1; field_simp
    rw [hrew, hsc]; refine dY (dW htri (by positivity)) ?_
    rw [show 1 / ε ^ 2 * (ε + 4 * (Y + 1) * exp (-Y)) =
      1 / ε + 4 / ε ^ 2 * (Y + 1) * exp (-Y) by field_simp]
    exact eM (d0 (by norm_num) hε0.le) (dX (dX (d0 (by norm_num) (by positivity))
        (by positivity)) (by positivity))
  · have hrew : ((Icc 1 K).sum fun k => (k : ℝ) ^ 2 * q ^ k / (1 - q ^ k) ^ 2) =
        1 / ε ^ 2 * (Icc 1 K).sum fun k => bA ((k : ℝ) * ε) := by
      rw [ed]; refine d5 rfl fun k hk => ?_
      have hkε : 0 < (k : ℝ) * ε := fr (ec.mpr (d2.mp hk).1) hε0
      have hqk : q ^ k = exp (-((k : ℝ) * ε)) := by simp only [q, ← ea]; congr 1; ring
      have h1s := (eK.mpr (d9.mpr (neg_lt_zero.mpr hkε))).ne'
      have hep := (eK.mpr (one_lt_exp_iff.mpr hkε)).ne'; have hex := (d3 ((k : ℝ) * ε)).ne'
      rw [hqk]; simp only [bA, if_neg hkε.ne', gx, fg]; field_simp
    have hr := bD bC (fun x hx => by
      by_cases h0 : x = 0 <;> [simp [bA, h0]; (simp only [bA, if_neg h0]; positivity)])
      (if_pos rfl) hε0 K
    have htri : |ε * (Icc 1 K).sum (fun k => bA ((k : ℝ) * ε)) - π ^ 2 / 3| ≤
        ε + 16 * (Y ^ 2 + 2) * exp (-Y) := by
      have := e7 (ε * (Icc 1 K).sum (fun k => bA ((k : ℝ) * ε)) - ∫ x in (0 : ℝ)..Y, bA x)
        ((∫ x in (0 : ℝ)..Y, bA x) - π ^ 2 / 3)
      rw [sub_add_sub_cancel] at this; linarith
    have hsc : |1 / ε ^ 2 * (Icc 1 K).sum (fun k => bA ((k : ℝ) * ε)) - π ^ 2 / (3 * ε ^ 3)| =
        1 / ε ^ 3 * |ε * (Icc 1 K).sum (fun k => bA ((k : ℝ) * ε)) - π ^ 2 / 3| := by
      rw [← eR (show 0 < 1 / ε ^ 3 by positivity), ← fs]; congr 1; field_simp
    rw [hrew, hsc]; refine dY (dW htri (by positivity)) ?_
    rw [show 1 / ε ^ 3 * (ε + 16 * (Y ^ 2 + 2) * exp (-Y)) =
      1 / ε ^ 2 + 16 / ε ^ 3 * (Y ^ 2 + 2) * exp (-Y) by field_simp]
    exact eM (d0 (by norm_num) (by positivity)) le_rfl
private noncomputable def bI (k : ℕ) : ℝ :=
  ∫ u in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), exp (-u) / u
private lemma bJ {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun u => exp (-u) / u) MeasureTheory.volume a b :=
  (ContinuousOn.div (continuous_exp.comp continuous_neg).continuousOn fM fun u hu => by
    rw [ev hab] at hu; exact ne_of_gt (fD ha hu.1)).intervalIntegrable
private lemma bK : Summable bI := by
  refine Summable.of_nonneg_of_le (fun k => fV
    (by exact_mod_cast Nat.le_succ (k + 1)) fun u hu => fh (d3 _).le
      (dY (by positivity) hu.1)) (fun k => ?_)
    ((summable_geometric_of_lt_one (d3 _).le (d9.mpr (by norm_num : (-1 : ℝ) < 0))).mul_left
      (exp (-1)))
  have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
  have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast fO k
  have hm := fk hle (bJ (by linarith) hle) intervalIntegrable_const
    (g := fun _ => exp (-((k + 1 : ℕ) : ℝ))) fun u hu =>
      dY ((fd (by linarith [hu.1])).mpr (le_mul_of_one_le_right (d3 _).le (dY h1 hu.1)))
        (ei.mpr (by linarith [hu.1]))
  have hlen : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  have hex : exp (-((k + 1 : ℕ) : ℝ)) = exp (-1) * exp (-1) ^ k := by
    rw [← ea, ← eP]; congr 1; push_cast; ring
  rwa [integral_const, fb, hlen, eY, hex] at hm
private lemma bL (M : ℕ) :
    (range M).sum bI = ∫ u in (1 : ℝ)..((M + 1 : ℕ) : ℝ), exp (-u) / u := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [fY, ih]; exact er (bJ gE (by exact_mod_cast fO m))
      (bJ (by exact_mod_cast fO m) (by exact_mod_cast Nat.le_succ _))
private lemma bM {N : ℕ} {u : ℝ} (hN : 1 ≤ N) (hu0 : 0 ≤ u) (huN : u ≤ N) :
    0 ≤ exp (-u) - (1 - u / (N : ℝ)) ^ N ∧
      (u ≤ (N : ℝ) / 2 → exp (-u) - (1 - u / (N : ℝ)) ^ N ≤ u ^ 2 / (N : ℝ) * exp (-u)) := by
  have hNp : 0 < (N : ℝ) := ec.mpr hN; set s := u / (N : ℝ); have hs0 : 0 ≤ s := fh hu0 hNp.le
  have hs1 : s ≤ 1 := (div_le_one hNp).mpr huN
  refine ⟨eE.mpr <| dY (d4 (by linarith)
    (by linarith [eg (-s)] : 1 - s ≤ exp (-s)) N) (gh <| by
      rw [← ea]; congr 1; simp only [s]; field_simp), fun hu2 => ?_⟩
  have hsh : s ≤ 1 / 2 := by simp only [s]; rw [eI hNp eV]; linarith
  have hm : MonotoneOn (fun t => log (1 - t) + t + t ^ 2) (Set.Icc 0 (1 / 2)) := by
    refine eC (convex_Icc 0 (1 / 2)) (((ContinuousOn.log (fp.sub fM) fun _ ht =>
        (eK.mpr (lt_of_le_of_lt ht.2 (by norm_num))).ne').add fM).add
        (continuousOn_pow 2))
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (((((differentiableAt_const 1).sub differentiableAt_id).log
          (eK.mpr (lt_trans ht.2 (by norm_num))).ne').add differentiableAt_id).add
          (differentiableAt_pow 2)).differentiableWithinAt)
      fun t ht => ?_
    rw [interior_Icc] at ht; have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd : HasDerivAt (fun r => log (1 - r) + r + r ^ 2) (t * (1 - 2 * t) / (1 - t)) t :=
      (((((gL t (1 : ℝ)).sub (et t)).log h1t.ne').add (et t)).add (eX 2 t)).congr_deriv
        (by simp only [Pi.sub_apply, id]; have := h1t.ne'; field_simp; ring)
    rw [hd.deriv]; exact fh (d7 ht.1.le (by linarith [ht.2])) h1t.le
  have hlb := hm ⟨le_rfl, by norm_num⟩ ⟨hs0, hsh⟩ hs0
  norm_num [log_one] at hlb
  have hpl : exp (-u) * exp (-(u ^ 2 / (N : ℝ))) ≤ (1 - s) ^ N := by
    rw [← eP, ← exp_log (fU (by linarith : 0 < 1 - s) N), log_pow]
    refine ei.mpr ?_
    have := dW (by linarith : -s - s ^ 2 ≤ log (1 - s)) hNp.le
    rwa [show (N : ℝ) * (-s - s ^ 2) = -u + -(u ^ 2 / N) by simp only [s]; field_simp; ring] at this
  linarith [dW (by linarith [eg (-(u ^ 2 / (N : ℝ)))] :
      1 - u ^ 2 / (N : ℝ) ≤ exp (-(u ^ 2 / (N : ℝ)))) (d3 (-u)).le]
private noncomputable def bN (N : ℕ) (u : ℝ) : ℝ :=
  1 / (N : ℝ) * (range N).sum fun k => (1 - u / (N : ℝ)) ^ k
private lemma bO {N : ℕ} (hNp : 0 < (N : ℝ)) {u : ℝ} (hu : u ≠ 0) :
    bN N u = (1 - (1 - u / (N : ℝ)) ^ N) / u := by
  have hne : 1 - u / (N : ℝ) ≠ 1 := fun h =>
    hu ((div_eq_zero_iff.mp (by linarith : u / (N : ℝ) = 0)).resolve_right hNp.ne')
  simp only [bN, geom_sum_eq hne, sub_sub_cancel_left]; field_simp; ring
private lemma bP {N : ℕ} (hN : 2 ≤ N) :
    ((range N).sum fun k => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) - log (N : ℝ) =
      (∫ u in (0 : ℝ)..1, bN N u) - ∫ u in (1 : ℝ)..(N : ℝ), (1 - u / (N : ℝ)) ^ N / u := by
  have hNp : 0 < (N : ℝ) := ec.mpr (by omega)
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hci : ∀ a b, IntervalIntegrable (bN N) MeasureTheory.volume a b := fun a b => by
    unfold bN; exact Continuous.intervalIntegrable (by fun_prop) a b
  have hgi : ((range N).sum fun k => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) =
      ∫ u in (0 : ℝ)..(N : ℝ), bN N u := by
    have hc := integral_comp_div (fun t => (range N).sum fun k => (1 - t) ^ k) hNp.ne' (a := 0)
      (b := (N : ℝ))
    simp only [zero_div, div_self hNp.ne', fb] at hc
    simp only [bN, one_div]; rw [fW, hc, inv_mul_cancel_left₀ hNp.ne',
      integral_finsetSum fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine d5 rfl fun k _ => ?_
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [integral_eq_sub_of_hasDerivAt (f := fun s => -((1 - s) ^ (k + 1)) / (k + 1 : ℕ))
      (fun t _ => ((((gL t (1 : ℝ)).sub (et t)).pow (k + 1)).neg.div_const _).congr_deriv
          (by simp only [Pi.sub_apply, id, fL]; field_simp; ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [zero_pow (Nat.succ_ne_zero k), div_eq_mul_inv]
  have h1p : (∫ u in (1 : ℝ)..(N : ℝ), bN N u) =
      log (N : ℝ) - ∫ u in (1 : ℝ)..(N : ℝ), (1 - u / (N : ℝ)) ^ N / u := by
    have hne : ∀ u ∈ Set.uIcc 1 (N : ℝ), u ≠ 0 := fun u hu =>
      (fD gE (ev h1N ▸ hu).1).ne'
    have hi1 : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume 1 N :=
      (fM.inv₀ hne).intervalIntegrable
    have hi2 : IntervalIntegrable (fun u => (1 - u / (N : ℝ)) ^ N / u) MeasureTheory.volume 1 N :=
      (ContinuousOn.div (by fun_prop) fM hne).intervalIntegrable
    rw [gK fun u hu => by rw [bO hNp (hne u hu), sub_div, one_div],
      f4 hi1 hi2, integral_inv_of_pos gE hNp, div_one]
  rw [hgi, ← er (hci 0 1) (hci 1 N), h1p]; ring
private lemma bQ :
    (∫ u in (0 : ℝ)..1, be u) - (∑' k : ℕ, bI k) = eulerMascheroniConstant := by
  have hg0i : IntervalIntegrable be MeasureTheory.volume 0 1 :=
    (bg.mono fun _ hu => (ev (zero_le_one' ℝ) ▸ hu).1).intervalIntegrable
  have hl1 : Tendsto (fun N : ℕ => ∫ u in (0 : ℝ)..1, bN N u)
      atTop (nhds (∫ u in (0 : ℝ)..1, be u)) := by
    rw [← gb]; refine eb ?_ (fo.div_atTop tendsto_natCast_atTop_atTop (a := (1 : ℝ)))
    filter_upwards [d1 2] with N hN
    have hNp : 0 < (N : ℝ) := ec.mpr (by omega)
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hfN : IntervalIntegrable (bN N) MeasureTheory.volume 0 1 := by
      unfold bN; exact Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [← f4 hfN hg0i, fl]
    simpa [integral_const, smul_eq_mul] using dY (abs_integral_le_integral_abs zero_le_one)
      (fk zero_le_one (hfN.sub hg0i).abs intervalIntegrable_const
        (g := fun _ => 1 / (N : ℝ)) fun u hu => by
        by_cases h0 : u = 0
        · simp [bN, be, h0, hNp.ne', hNp.le]
        · have hup := lt_of_le_of_ne hu.1 (Ne.symm h0)
          have hpa := bM (by omega : 1 ≤ N) hu.1 (by linarith [hu.2])
          simp only [be, if_neg h0, bO hNp h0]
          rw [show (1 - (1 - u / (N : ℝ)) ^ N) / u - (1 - exp (-u)) / u =
            (exp (-u) - (1 - u / (N : ℝ)) ^ N) / u by ring, d6 (fh hpa.1 hup.le)]
          refine dY (d0 (hpa.2 (by linarith [hu.2])) hup.le) ?_
          rw [show u ^ 2 / (N : ℝ) * exp (-u) / u = u * exp (-u) / N by field_simp]
          exact d0 (mul_le_one₀ hu.2 (d3 _).le (e5.mpr (by linarith))) hNp.le)
  have hl2 : Tendsto (fun N : ℕ => ∫ u in (1 : ℝ)..(N : ℝ), (1 - u / (N : ℝ)) ^ N / u)
      atTop (nhds (∑' k, bI k)) := by
    have hts : Tendsto (fun N : ℕ => ∫ u in (1 : ℝ)..(N : ℝ), exp (-u) / u)
        atTop (nhds (∑' k, bI k)) :=
      (bK.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)).congr' (by
        filter_upwards [d1 1] with N hN
        simp only [Function.comp_apply]; rw [bL (N - 1), gc hN])
    suffices hd : Tendsto (fun N : ℕ => (∫ u in (1 : ℝ)..(N : ℝ), exp (-u) / u) -
        ∫ u in (1 : ℝ)..(N : ℝ), (1 - u / (N : ℝ)) ^ N / u) atTop (nhds 0) by
      simpa using hts.sub hd
    have hdec : Tendsto (fun N : ℕ => (N : ℝ) * exp (-(N : ℝ) / 2)) atTop (nhds 0) := by
      have hm := ((eF 1).comp ((tendsto_id.atTop_div_const eV).comp en)).const_mul 2; rw [eJ] at hm
      exact hm.congr fun N => by simp only [Function.comp_apply, id, gN, neg_div]; ring
    refine eb ?_ (by
      simpa using (fo.div_atTop tendsto_natCast_atTop_atTop (a := (4 : ℝ))).add hdec)
    filter_upwards [d1 4] with N hN
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    have hip : ∀ {a b}, 1 ≤ a → a ≤ b →
        IntervalIntegrable (fun u => (1 - u / (N : ℝ)) ^ N / u) MeasureTheory.volume a b :=
      fun ha hab => (ContinuousOn.div (by fun_prop) fM fun u hu => by
        exact (fD gE (dY ha (ev hab ▸ hu).1)).ne'
      ).intervalIntegrable
    rw [← f4 (bJ gE (by linarith)) (hip le_rfl (by linarith)),
      ey (fV (by linarith) fun u hu => by
        rw [← sub_div]
        exact fh (bM (by omega) (by linarith [hu.1]) hu.2).1 (by linarith [hu.1])),
      ← integral_add_adjacent_intervals (b := (N : ℝ) / 2)
        ((bJ gE (by linarith)).sub (hip le_rfl (by linarith)))
        ((bJ (by linarith) (by linarith)).sub (hip (by linarith) (by linarith)))]
    refine eM ?_ ?_
    · refine dY (fk (by linarith) ((bJ gE (by linarith)).sub (hip le_rfl (by linarith)))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
        (g := fun u => 1 / (N : ℝ) * (u * exp (-u))) fun u hu => ?_) ?_
      · have hup : 0 < u := by linarith [hu.1]
        rw [← sub_div]
        refine dY (d0 ((bM (by omega) hup.le (by linarith [hu.2])).2 hu.2) hup.le) (gh ?_)
        field_simp
      · rw [fW, integral_eq_sub_of_hasDerivAt (f := fun t => -(t + 1) * exp (-t))
          (fun u _ => (((et u).add_const 1).neg.mul
            (et u).neg.exp).congr_deriv (by simp only [Pi.neg_apply, id]; ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have he1 : exp (-1) ≤ 1 := e5.mpr (by norm_num : (-1 : ℝ) ≤ 0)
        have hnn : 0 ≤ ((N : ℝ) / 2 + 1) * exp (-((N : ℝ) / 2)) := by positivity
        rw [one_div_mul_eq_div]; exact d0 (by linarith) (by linarith)
    · have hm := fk (by linarith : (N : ℝ) / 2 ≤ N)
        ((bJ (by linarith) (by linarith)).sub (hip (by linarith) (by linarith)))
        intervalIntegrable_const (g := fun _ => exp (-(N : ℝ) / 2)) fun u hu => by
          have hp : 0 ≤ (1 - u / (N : ℝ)) ^ N / u :=
            fh (eL (eE.mpr ((div_le_one (by linarith)).mpr hu.2)) N) (by linarith [hu.1])
          have hd : exp (-u) / u ≤ exp (-u) := (fd (by linarith [hu.1])).mpr
              (le_mul_of_one_le_right (d3 _).le (by linarith [hu.1]))
          linarith [ei.mpr (by linarith [hu.1] : -u ≤ -(N : ℝ) / 2)]
      simp only [integral_const, fb] at hm
      linarith [dX (by linarith : (N : ℝ) - N / 2 ≤ N) (d3 (-(N : ℝ) / 2)).le]
  have hγ : Tendsto (fun N : ℕ =>
      ((range N).sum fun k => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) - log (N : ℝ))
      atTop (nhds eulerMascheroniConstant) := by
    simpa [harmonic, one_div] using tendsto_harmonic_sub_log
  refine tendsto_nhds_unique ((hl1.sub hl2).congr' ?_) hγ
  filter_upwards [d1 2] with N hN; exact (bP hN).symm
private noncomputable def bR (x : ℝ) : ℝ :=
  if x = 0 then 0 else x * (1 - exp (-(1 / x ^ 2)))
private lemma bS {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bR x ∧ bR x ≤ 1 := by
  by_cases h0 : x = 0
  · simp [bR, h0]
  · have h1s : 0 ≤ 1 - exp (-(1 / x ^ 2)) := eE.mpr (e5.mpr (neg_nonpos.mpr (by positivity)))
    simp only [bR, if_neg h0]; refine ⟨d7 hx h1s, ?_⟩
    by_cases hx1 : x ≤ 1
    · exact mul_le_one₀ hx1 h1s (by linarith [d3 (-(1 / x ^ 2))])
    · refine dY (dW (by linarith [eg (-(1 / x ^ 2))] : _ ≤ 1 / x ^ 2) hx) ?_
      rw [show x * (1 / x ^ 2) = 1 / x by field_simp]; exact div_le_one_of_le₀ (by linarith) hx
private lemma bT : ContinuousOn bR (Set.Ici 0) := by
  intro x hx; by_cases h0 : x = 0
  · subst h0; rw [ContinuousWithinAt, bR, if_pos rfl, Metric.tendsto_nhdsWithin_nhds]
    refine fun ε hε => ⟨ε, hε, fun t (ht : 0 ≤ t) htd => ?_⟩
    simp only [dist_eq, sub_zero, d6 ht, d6 (bS ht).1] at htd ⊢; by_cases ht0 : t = 0
    · simpa [bR, ht0] using hε
    · simp only [bR, if_neg ht0]
      exact lt_of_le_of_lt (eo ht (by linarith [d3 (-(1 / t ^ 2))])) htd
  · have hp := lt_of_le_of_ne hx (Ne.symm h0)
    have hc : ContinuousAt (fun t : ℝ => t * (1 - exp (-(1 / t ^ 2)))) x :=
      continuousAt_id.mul (continuousAt_const.sub (continuous_exp.continuousAt.comp
        (continuousAt_const.div (continuousAt_id.pow 2) (gg 2 h0)).neg))
    exact (hc.congr (by
      filter_upwards [lt_mem_nhds hp] with t (ht : 0 < t)
      exact (if_neg ht.ne').symm)).continuousWithinAt
private lemma bU {T : ℝ} (hT : 2 ≤ T) :
    |(∫ x in (0 : ℝ)..T, bR x) -
      (log T + (1 - eulerMascheroniConstant) / 2)| ≤ 2 / T ^ 2 := by
  set δ := 1 / T ^ 2; have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := (div_lt_one (by positivity)).mpr (by linarith [d4 eV.le hT 2])
  have hpart : ∀ {a}, 0 < a → a < T → (∫ x in a..T, bR x) =
      (1 - exp (-δ)) / (2 * δ) - a ^ 2 / 2 * (1 - exp (-(1 / a ^ 2))) +
        1 / 2 * ∫ u in δ..(1 / a ^ 2), exp (-u) / u := fun {a} ha haT => by
    have h0 := integral_eq_sub_of_hasDerivAt (f := fun s => s ^ 2 / 2 * (1 - exp (-(1 / s ^ 2))) -
        1 / 2 * ∫ u in δ..(1 / s ^ 2), exp (-u) / u) (fun x hx => by
        rw [ev haT.le] at hx; have hxp := fD ha hx.1
        have hdi : HasDerivAt (fun s : ℝ => 1 / s ^ 2) (-2 / x ^ 3) x :=
          (HasDerivAt.congr_of_eventuallyEq ((eX 2 x).inv (gg 2 hxp.ne'))
            (ff fun _ => one_div _)).congr_deriv (by field_simp; ring)
        have hc : ContinuousAt (fun u => exp (-u) / u) (1 / x ^ 2) :=
          (continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id (by positivity)
        have hftc := integral_hasDerivAt_right
          ((ContinuousOn.div (continuous_exp.comp continuous_neg).continuousOn fM
            fun u hu => (fD (lt_min hδ0 (by positivity)) hu.1).ne').intervalIntegrable)
          (((continuous_exp.comp continuous_neg).measurable.div
            measurable_id).stronglyMeasurable.stronglyMeasurableAtFilter) hc
        refine ((((eX 2 x).div_const 2).mul (hdi.neg.exp.const_sub 1)).sub
          ((hftc.comp x hdi).const_mul (1 / 2))).congr_deriv ?_
        simp only [bR, if_neg hxp.ne', Pi.neg_apply, Pi.div_apply, Function.comp_apply, id]
        have := hxp.ne'; field_simp; ring)
      ((bT.mono fun x hx => by
        rw [ev haT.le] at hx
        exact eS.mpr (dY ha.le hx.1)).intervalIntegrable)
    have hTd : T ^ 2 / 2 = 1 / (2 * δ) := by simp only [δ]; field_simp
    have hd : 1 / T ^ 2 = δ := rfl; rw [h0, hd, integral_same, hTd]; ring
  have hg0i : ∀ {a b}, 0 ≤ a → a ≤ b → IntervalIntegrable be MeasureTheory.volume a b :=
    fun ha hab => (bg.mono fun _ hu => by
      rw [ev hab] at hu; exact eS.mpr (dY ha hu.1)).intervalIntegrable
  set an : ℕ → ℝ := fun m => 1 / sqrt ((m + 2 : ℕ) : ℝ)
  have han0 : Tendsto an atTop (nhds 0) := fo.div_atTop <|
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x => (fN x).symm).comp
      (en.comp (tendsto_add_atTop_nat 2))
  have hanp : ∀ m, 0 < an m := fun _ => by positivity
  have han1 : ∀ m, an m < 1 := fun m => (div_lt_one (fy.mpr (by positivity))).mpr <| by
    rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < m + 2))
  have hlhs := (bE (show 0 < T by linarith)
    ((bT.mono fun _ hx => by
      rw [ev (by linarith)] at hx; exact eS.mpr hx.1).intervalIntegrable)).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ han0 (ff hanp))
  have hmid : Tendsto (fun m => an m ^ 2 / 2 * (1 - exp (-((m + 2 : ℕ) : ℝ)))) atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun m => an m ^ 2) (fun m => ?_) (by simpa using han0.pow 2)
    have h1s : 0 ≤ 1 - exp (-((m + 2 : ℕ) : ℝ)) := eE.mpr (e5.mpr (neg_nonpos.mpr (by positivity)))
    rw [ey (d7 (by positivity) h1s)]
    exact dY (eo (by positivity) (by linarith [d3 (-((m + 2 : ℕ) : ℝ))])) (by linarith [ew (an m)])
  have hrhs := ((tendsto_const_nhds (x := (1 - exp (-δ)) / (2 * δ))).sub hmid).add
    (((tendsto_const_nhds (x := 2 * log T - ∫ u in δ..1, be u)).add
      (bK.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).const_mul (1 / 2))
  have heval := tendsto_nhds_unique hlhs (hrhs.congr fun m => by
    have hsq : 1 / an m ^ 2 = ((m + 2 : ℕ) : ℝ) := by
      simp only [an, div_pow, one_pow, one_div_one_div]; exact fT (by positivity)
    have hd1 : (∫ u in δ..1, exp (-u) / u) = 2 * log T - ∫ u in δ..1, be u := by
      have hii : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume δ 1 :=
        (fM.inv₀ fun u hu => by
          rw [ev hδ1.le] at hu; exact (fD hδ0 hu.1).ne').intervalIntegrable
      have hcg : (∫ u in δ..1, exp (-u) / u) = ∫ u in δ..1, (u⁻¹ - be u) :=
        gK fun u hu => by
          rw [ev hδ1.le] at hu; have hup := fD hδ0 hu.1
          simp only [be, if_neg hup.ne']; field_simp; ring
      rw [hcg, f4 hii (hg0i hδ0.le hδ1.le), integral_inv_of_pos hδ0 gE]
      simp only [δ, one_div_one_div, log_pow]; ring
    symm; simp only [Function.comp_apply]
    rw [hpart (hanp m) (by linarith [han1 m]), hsq, ← er (bJ hδ0 hδ1.le)
        (bJ gE (Nat.one_le_cast.mpr (fO (m + 1)))),
      hd1, ← bL (m + 1)])
  have hsp := er (hg0i le_rfl hδ0.le) (hg0i hδ0.le hδ1.le)
  have hrem : (∫ x in (0 : ℝ)..T, bR x) - (log T + (1 - eulerMascheroniConstant) / 2) =
      ((1 - exp (-δ)) / (2 * δ) - 1 / 2) + 1 / 2 * ∫ u in (0 : ℝ)..δ, be u := by
    simp only [sub_zero] at heval; linarith [bQ]
  have h2δ : 0 < 2 * δ := by positivity
  have hb1 : |(1 - exp (-δ)) / (2 * δ) - 1 / 2| ≤ δ / 2 := gj.mpr
    ⟨by rw [le_sub_iff_add_le, eH h2δ]
        linarith [bj hδ0.le, ew δ,
          show (-(δ / 2) + 1 / 2) * (2 * δ) = δ - δ ^ 2 by ring],
     by rw [sub_le_iff_le_add, fd h2δ]
        linarith [eg (-δ), ew δ,
          show (δ / 2 + 1 / 2) * (2 * δ) = δ + δ ^ 2 by ring]⟩
  have hg01 : ∀ u, 0 ≤ u → be u ≤ 1 := fun u hu => by
    by_cases h0 : u = 0
    · simp [be, h0]
    · simp only [be, if_neg h0]
      exact (div_le_one (lt_of_le_of_ne hu (Ne.symm h0))).mpr (by linarith [eg (-u)])
  have hb2 : |1 / 2 * ∫ u in (0 : ℝ)..δ, be u| ≤ δ / 2 := by
    rw [d6 (d7 (by norm_num) (fV hδ0.le fun u hu => (bf hu.1).le))]
    have hm := fk hδ0.le (hg0i le_rfl hδ0.le) intervalIntegrable_const
      (g := fun _ => (1 : ℝ)) fun u hu => hg01 u hu.1
    simp only [integral_const, fb, sub_zero, eO] at hm; linarith
  rw [hrem]; have htri := e7 ((1 - exp (-δ)) / (2 * δ) - 1 / 2) (1 / 2 * ∫ u in (0 : ℝ)..δ, be u)
  have h2 : δ ≤ 2 / T ^ 2 := by
    have : 2 / T ^ 2 = 2 * δ := by simp only [δ]; ring
    linarith
  linarith
private lemma bV {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (h : Continuous f) (a b : ℝ) :
  IntervalIntegrable f MeasureTheory.volume a b := h.intervalIntegrable a b
private lemma bW {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c :=
  dW h ha
private lemma bX {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : b * a ≤ c * a :=
  dX h ha
private lemma bY {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : 1 / b ≤ 1 / a :=
  eD ha h
private lemma bZ {a b c : ℝ} (h : 0 ≤ a) (hb : 0 < b) (hc : b ≤ c) : a / c ≤ a / b :=
  fQ h hb hc
private lemma b3 {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c :=
  d0 h hc
private lemma b4 {a b : ℝ} (h : 0 ≤ a) (hb : b ≤ 1) : a * b ≤ a :=
  eo h hb
private lemma b5 {a b : ℝ} (h : 0 ≤ a) (hb : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n :=
  d4 h hb n
private lemma b6 {α : Type*} {l : Filter α} {f : α → ℝ} {x : ℝ} {s : Set ℝ}
  (h : Tendsto f l (nhds x)) (hs : ∀ᶠ n in l, f n ∈ s) : Tendsto f l (nhdsWithin x s) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f h hs
private lemma b7 : (3 : ℝ) < π := by
 have h:=sin_lt (gG f0 (by norm_num : (0:ℝ)<6));rw [sin_pi_div_six] at h;linarith
private lemma b8 : Tendsto saddleScale atTop (nhds 0) :=
  fo.div_atTop (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
  fun x => (fN x).symm).comp
  (en.const_mul_atTop (by norm_num : (0 : ℝ) < 6)))
private lemma b9 : ∀ᶠ n in atTop, 0 < saddleScale n := by
 filter_upwards [d1 1] with n hn
 exact gG f0 (fy.mpr (by positivity))
private lemma ca {p : ℝ} (hp : 0 < p) :
  Tendsto (fun n : ℕ => saddleScale n ^ p) atTop (nhds 0) := by
 have h:=((continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto).comp b8
 rwa [zero_rpow hp.ne'] at h
private lemma cb {p : ℝ} (hp : 0 < p) :
  Tendsto (fun n : ℕ => saddleScale n ^ (-p)) atTop atTop :=
  (tendsto_inv_nhdsGT_zero.comp (b6
  (ca hp) (by
  filter_upwards [b9] with n h; exact gv h p))).congr'
  (by filter_upwards [b9] with n h; exact (gd h.le p).symm)
private lemma cc : Tendsto cutoffMult atTop atTop :=
  tendsto_nat_floor_atTop.comp (cb (by norm_num : (0 : ℝ) < 3 / 4))
private lemma cd {t : ℝ} (ht : 0 ≤ t) : exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
 have hm : MonotoneOn (fun s:ℝ=>1-s+s^2/2-exp (-s)) (Set.Ici 0) :=
  eC (gB 0) (by fun_prop)
   (fun _ _=>(by fun_prop : DifferentiableAt ℝ _ _).differentiableWithinAt) fun s hs=> by
    rw [gO] at hs; have hd : HasDerivAt (fun r=>1-r+r^2/2-exp (-r)) (-1+s+exp (-s)) s :=
     ((((et s).const_sub 1).add ((eX 2 s).div_const 2)).sub (f5 s).exp).congr_deriv (by ring)
    rw [hd.deriv];linarith [eg (-s)]
 have h0:=hm (eS.mpr le_rfl) ht ht;norm_num at h0;linarith
private lemma ce {w : ℝ} (hw : |w| ≤ 1 / 2) :
  |log (1 + w) - w| ≤ 2 * w ^ 2 := by
 have h:=abs_log_sub_add_sum_range_le (by rw [gy];linarith : |-w| < 1) 1
 simp only [sum_range_one,Nat.cast_zero,gH,div_one,gN,sub_neg_eq_add,gy] at h
 rw [show -w+log (1+w)=log (1+w)-w by ring] at h
 exact h.trans ((bZ (ew |w|) (by norm_num : (0:ℝ)<1/2)
  (by linarith)).trans_eq (by rw [sq_abs];ring))
private lemma cf {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
  0 ≤ -log (1 - u) - u ∧ -log (1 - u) - u ≤ 2 * u ^ 2 := by
 have hlo:=log_le_log (by linarith) (by linarith [eg (-u)] : 1-u≤exp (-u))
 rw [log_exp] at hlo;have hhi:=ce (w := -u) (by rw [gy,d6 hu0];exact hu1)
 rw [←sub_eq_add_neg,neg_sq] at hhi;exact ⟨by linarith,by linarith [(gj.mp hhi).1]⟩
private lemma cg (n : ℕ) (f : ℕ → ℝ) :
  (Icc 1 n).sum f = (range n).sum (fun k => f (k + 1)) := by
 induction n with
 | zero=>simp
 | succ m ih=>rw [sum_Icc_succ_top (by omega),fY,ih]
private lemma ch (n : ℕ) (f : ℕ → ℝ) :
  (Icc 2 (n + 1)).sum f = (Icc 1 n).sum (fun j => f (j + 1)) := by
 induction n with
 | zero=>simp
 | succ m ih =>
  rw [sum_Icc_succ_top (Nat.le_add_left 2 m),ih,sum_Icc_succ_top (Nat.le_add_left 1 m)]
private lemma ci {y : ℝ} (hy : 0 < y) :
  HasSum (fun k : ℕ => exp (-y) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (-log (1 - exp (-y))) := by
 have hA : |exp (-y)| < 1:= by rw [eR (d3 _)];exact d9.mpr (by linarith)
 simpa [Nat.cast_succ] using hasSum_pow_div_log_of_abs_lt_one hA
private lemma cj (n : ℕ) (y : ℝ) :
  (Icc 1 n).sum (fun j => exp (-(j : ℝ) * y) / (j : ℝ)) =
  (range n).sum (fun k => exp (-y) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
 rw [cg]
 exact d5 rfl fun k _=> by rw [←ea];congr 2;ring
private lemma ck (n : ℕ) {y : ℝ} (hy : 0 < y) :
  (Icc 1 n).sum (fun j => exp (-(j : ℝ) * y) / (j : ℝ)) ≤ -log (1 - exp (-y)) := by
 rw [cj];exact sum_le_hasSum (range n) (fun _ _=> by positivity) (ci hy)
private lemma cl (n : ℕ) {y : ℝ} (hy : 0 < y) :
  (Icc 1 n).sum (fun j => exp (-(j : ℝ) * y)) =
  exp (-y) * (1 - exp (-(n : ℝ) * y)) / (1 - exp (-y)) := by
 set u:=exp (-y);have hu1 : u<1:=d9.mpr (by linarith)
 have h1 : (Icc 1 n).sum (fun j=>exp (-(j:ℝ)*y))=u*(range n).sum (fun k=>u^k):= by
  rw [cg,ed]; refine d5 rfl fun k _ => ?_
  rw [←pow_succ'];dsimp only [u];rw [←ea];congr 1;ring
 have hun : u^n=exp (-(n:ℝ)*y):= by dsimp only [u];rw [←ea];congr 1;ring
 rw [h1,geom_sum_eq hu1.ne,hun]
 have : u-1≠0:= by linarith
 have : 1-u≠0:= by linarith
 field_simp;ring
private lemma cm (n : ℕ) {y : ℝ} (hy : 0 < y) :
  (Icc 1 n).sum (fun j => exp (-(j : ℝ) * y)) ≤ 1 / y := by
 rw [cl n hy];have hu1 : exp (-y)<1:=d9.mpr (by linarith)
 refine (b3 (b4 (d3 _).le (by linarith [d3 (-(n:ℝ)*y)])) (by linarith)).trans ?_
 rw [show exp (-y)/(1-exp (-y))=1/(exp y-1) by
  rw [div_eq_div_iff (by linarith) (eK.mpr (one_lt_exp_iff.mpr hy)).ne']
  simp only [eY,go,eO,← eP,fJ,fm]]
 exact bY hy (by linarith [eg y])
private lemma cn (J K : ℕ) (hJ : 1 ≤ J) :
  (Icc 1 K).sum (fun j => if J < j then 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) else 0) ≤
  1 / (J : ℝ) := by
 suffices ∀ K,(Icc 1 K).sum (fun j =>
  if J<j then 1/((j-1:ℕ):ℝ)-1/(j:ℝ) else 0) =
  1/(J:ℝ)-1/((max J K:ℕ):ℝ) by
  rw [this K];linarith [show (0:ℝ)≤1/((max J K:ℕ):ℝ) by positivity]
 intro K;induction K with
 | zero=>simp
 | succ k ih =>
  rw [sum_Icc_succ_top (by omega),ih];by_cases h : J<k+1
  · rw [if_pos h,fL,max_eq_right (by omega),max_eq_right (by omega)];ring
  · rw [if_neg h,max_eq_left (by omega),max_eq_left (by omega),e6]
private lemma co {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (j : ℕ) :
  (j : ℝ) * u ^ (j - 1) * (1 - u) ≤ 1 - u ^ j := by
 rcases eq_or_lt_of_le hu1 with rfl | hlt
 · simp
 · have hge : (j:ℝ)*u^(j-1)≤(range j).sum (fun i=>u^i):= by
    rw [show (j:ℝ)*u^(j-1)=(range j).sum (fun _=>u^(j-1)) by simp [sum_const]]
    exact ee fun i hi =>
     eh hu0 hu1 (by have:=d8.mp hi;omega)
   have hm:=bX hge (eE.mpr hu1);rw [geom_sum_eq hlt.ne] at hm; have : u-1≠0:= by linarith
   linarith [show (u^j-1)/(u-1)*(1-u)=1-u^j by field_simp;ring]
private lemma cp {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (j : ℕ) :
  (j : ℝ) * u ^ j * (1 - u) ≤ 1 - u ^ j :=
  (bX (bW
  (eh hu0 hu1 (Nat.sub_le j 1)) (ef j))
  (eE.mpr hu1)).trans (co hu0 hu1 j)
private lemma cq {n k : ℕ} (hk : 2 ≤ k) (hε : 0 < saddleScale n) :
  1 ≤ partPartitionFn n k * (1 - exp (-saddleScale n) ^ k) := by
 set q:=exp (-saddleScale n);have hqz : 0<q:=d3 _
 have hq1 : q<1:=d9.mpr (by linarith)
 have hd1 : 0<1-q^k:=eK.mpr (ex hqz.le hq1 (by omega))
 have hd2 : 0<1-q^(k-1):=eK.mpr (ex hqz.le hq1 (by omega))
 change 1≤((1-q^(k*(cutoffMult n+1)))/(1-q^k) + q^((k-1)*(cutoffMult n+1))/(1-q^(k-1)))*(1-q^k)
 rw [add_mul,div_mul_cancel₀ _ hd1.ne']
 have h1 : q^(k*(cutoffMult n+1))≤q^((k-1)*(cutoffMult n+1)) :=
  eh hqz.le hq1.le (Nat.mul_le_mul_right _ (by omega))
 have h2 : 1≤(1-q^k)/(1-q^(k-1)) :=
  (one_le_div hd2).mpr (by linarith [eh hqz.le hq1.le (by omega : k-1≤k)])
 have h3:=bW h2 (eL hqz.le ((k-1)*(cutoffMult n+1)))
 rw [eO,← gA,mul_div_right_comm] at h3;linarith
private lemma cr {y : ℕ → ℝ} (hyp : ∀ᶠ n in atTop, 0 < y n)
  (hyt : Tendsto y atTop (nhds 0)) {c : ℝ} (hc : 0 < c) :
  Tendsto (fun n : ℕ => y n * (-log (1 - exp (-(c * y n))))) atTop (nhds 0) := by
 have hcy : Tendsto (fun n=>c*y n) atTop (nhds 0):= by simpa using hyt.const_mul c
 have hCp : ∀ᶠ n in atTop,0<c*y n:= by filter_upwards [hyp] with n hy;exact fr hc hy
 have hz : Tendsto (fun n=>(c*y n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp (b6 hcy hCp)
 have h1 : Tendsto (fun n:ℕ=>y n*(-log (c*y n))) atTop (nhds 0):= by
  have hm:=((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hz).const_mul (1/c)
  rw [eJ] at hm
  exact hm.congr' (by
   filter_upwards [hyp] with n hy
   simp only [Function.comp_apply,gN,eY,e6,log_inv,div_inv_eq_mul]
   field_simp)
 have h2 : Tendsto (fun n:ℕ=>y n*bc (c*y n)) atTop (nhds 0):= by
  have hc0:=(bh 0 (eS.mpr le_rfl)).tendsto.comp (b6 hcy
   (by filter_upwards [hCp] with n h;exact h.le))
  simpa [bc] using hyt.mul hc0
 have h12:=h1.add h2;rw [e6] at h12;refine h12.congr' ?_
 filter_upwards [hCp] with n hcy'
 have hS : 0<1-exp (-(c*y n)):=eK.mpr (d9.mpr (by linarith))
 simp only [bc,if_neg hcy'.ne',gZ hS.ne' hcy'.ne'];ring
private lemma cs {y : ℕ → ℝ} (hyp : ∀ᶠ n in atTop, 0 < y n)
  (hyt : Tendsto y atTop (nhds 0))
  (htL : Tendsto (fun n : ℕ => exp (-(n : ℝ) * y n) / y n) atTop (nhds 0)) :
  Tendsto (fun n : ℕ =>
  (Icc 1 n).sum (fun j => log (1 + exp (-(j : ℝ) * y n) / (j : ℝ))) + log (y n))
  atTop (nhds (-eulerMascheroniConstant)) := by
 have htE : Tendsto (fun n : ℕ =>
  (Icc 1 n).sum (fun j=>log (1+1/(j:ℝ))-1/(j:ℝ)))
  atTop (nhds (-eulerMascheroniConstant)):= by
  have hr : Tendsto (fun n:ℕ=>(1:ℝ)+1/(n:ℝ)) atTop (nhds 1):= by
   simpa using fo.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop en)
  have hrl:=hr.log one_ne_zero;rw [log_one] at hrl
  have h1 : Tendsto (fun n:ℕ=>log ((n+1:ℕ):ℝ)-log (n:ℝ)) atTop (nhds 0) := hrl.congr' (by
   filter_upwards [d1 1] with n hn
   have hnp : 0<(n:ℝ):=ec.mpr hn
   rw [←gZ (by positivity) hnp.ne'];congr 1;push_cast;field_simp)
  have h12:=h1.add tendsto_harmonic_sub_log.neg;rw [gH] at h12; refine h12.congr fun n => ?_
  have hlt : ∀ k:ℕ,(Icc 1 k).sum (fun j=>log (1+1/(j:ℝ)))=log ((k+1:ℕ):ℝ):= by
   intro k;induction k with
   | zero=>simp
   | succ m ih =>
    rw [sum_Icc_succ_top (by omega),ih,
     show 1+1/((m+1:ℕ):ℝ)=((m+2:ℕ):ℝ)/((m+1:ℕ):ℝ) by
      push_cast;field_simp;ring,← log_mul (by positivity) (by positivity)]
    congr 1;field_simp
  rw [eu,hlt n,show (Icc 1 n).sum (fun j=>1/(j:ℝ))=(harmonic n:ℝ) by
   rw [harmonic,cg,Rat.cast_sum]
   exact d5 rfl fun _ _=> by push_cast;simp [one_div]];ring
 have hsR : Tendsto (fun n : ℕ =>
  (Icc 1 n).sum (fun j=>exp (-(j:ℝ)*y n)/(j:ℝ))+log (y n)) atTop (nhds 0):= by
  have htf0 : Tendsto (fun n:ℕ=>bc (y n)) atTop (nhds 0):= by
   have h:=(bh 0 (eS.mpr le_rfl)).tendsto.comp (b6 hyt
    (by filter_upwards [hyp] with n h;exact h.le))
   simpa only [Function.comp_def,bc,↓reduceIte] using h
  refine eb ?_ (by simpa using htf0.norm.add htL)
  filter_upwards [hyp] with n hy
  set rem := ∑' k:ℕ,exp (-y n)^(k+n+1)/((k+n+1:ℕ):ℝ)
  have hreq : -log (1-exp (-y n)) - (Icc 1 n).sum (fun j=>exp (-(j:ℝ)*y n)/(j:ℝ))=rem:= by
   have hsh:=((hasSum_nat_add_iff' n).mpr (ci hy)).tsum_eq
   dsimp only [rem];simp only [add_assoc] at hsh ⊢;rw [cj];linarith
  have hg : HasSum (fun k:ℕ=>exp (-y n)^(n+1)*exp (-y n)^k) (exp (-y n)^(n+1)/(1-exp (-y n))) :=
   (hasSum_geometric_of_lt_one (d3 _).le (d9.mpr (by linarith))).mul_left _
  have hpt : ∀ k:ℕ,exp (-y n)^(k+n+1)/((k+n+1:ℕ):ℝ) ≤ exp (-y n)^(n+1)*exp (-y n)^k:= fun k=> by
   rw [←pow_add,add_comm (n+1) k]; exact gW (by positivity) (Nat.one_le_cast.mpr (by omega))
  have hrL : rem≤exp (-(n:ℝ)*y n)/y n:= by
   have h1 : rem≤exp (-y n)^(n+1)/(1-exp (-y n)):=hg.tsum_eq ▸ Summable.tsum_le_tsum hpt
    (Summable.of_nonneg_of_le (fun _=> by positivity) hpt hg.summable) hg.summable
   have hdN : y n*exp (-y n)≤1-exp (-y n):= by
    have hm:=bX (eg (y n)) (d3 (-y n)).le; rw [add_mul,eY,← eP,f6,fm] at hm;linarith
   refine h1.trans ((bZ (by positivity) (by positivity) hdN).trans_eq ?_)
   rw [pow_succ,mul_div_mul_right _ _ (d3 _).ne',← ea];congr 2;ring
  have hS : 0<1-exp (-y n):=eK.mpr (d9.mpr (by linarith))
  have htf : bc (y n) = -log (1-exp (-y n))+log (y n):= by
   simp only [bc,if_neg hy.ne',gZ hS.ne' hy.ne'];ring
  rw [show (Icc 1 n).sum (fun j=>exp (-(j:ℝ)*y n)/(j:ℝ))+log (y n) = bc (y n)-rem by linarith,fl]
  have hab:=abs_sub (bc (y n)) rem; rw [d6 (tsum_nonneg fun _=> by positivity : 0≤rem)] at hab
  rw [neg_mul] at hrL;linarith
 have heL : Tendsto (fun n:ℕ=>(Icc 1 n).sum (fun j =>
  (log (1+exp (-(j:ℝ)*y n)/(j:ℝ))-exp (-(j:ℝ)*y n)/(j:ℝ)) -
   (log (1+1/(j:ℝ))-1/(j:ℝ)))) atTop (nhds 0):= by
  have hMj : Tendsto (fun n =>
   3*(y n*(-log (1-exp (-y n))))+4*y n) atTop (nhds 0):= by
   simpa using ((cr hyp hyt zero_lt_one).const_mul 3).add (hyt.const_mul 4)
  refine eb ?_ hMj
  filter_upwards [hyp,hyt.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hy hY
  have hlip (a b:ℝ) (ha : 0≤a) (hab : a≤b) : |(log (1+a)-a)-(log (1+b)-b)| ≤ b*(b-a):= by
   have ha1 : 0<1+a:= by linarith
   have hb1 : 0<1+b:= by linarith
   have h1:=log_le_sub_one_of_pos (gG hb1 ha1); have h2:=log_le_sub_one_of_pos (gG ha1 hb1)
   rw [gZ hb1.ne' ha1.ne',show (1+b)/(1+a)-1=(b-a)/(1+a) by
    field_simp;ring] at h1
   rw [gZ ha1.ne' hb1.ne',show (1+a)/(1+b)-1 = -((b-a)/(1+b)) by
    field_simp;ring] at h2
   have h3 : (b-a)/(1+a)≤b-a:=gW (by linarith) (by linarith)
   have h4 : b-a-(b-a)/(1+b)≤b*(b-a):= by
    rw [show b-a-(b-a)/(1+b)=b*(b-a)/(1+b) by field_simp;ring]
    exact gW (d7 (ha.trans hab) (eE.mpr hab)) (by linarith)
   exact gj.mpr ⟨by linarith,by linarith⟩
  set J0:ℕ:=Nat.floor (1/y n)
  have h1y : ((1:ℕ):ℝ)≤1/y n:= by rw [fB];exact (one_le_div hy).mpr (by linarith)
  have hJ0 : 1≤J0:=fG h1y
  refine (norm_sum_le _ _).trans ((sum_le_sum (s:=Icc 1 n) (g:= fun j : ℕ =>
   3*(y n*(exp (-(j:ℝ)*y n)/(j:ℝ))) +
    2*(if J0<j then 1/((j-1:ℕ):ℝ)-1/(j:ℝ) else 0)) fun j hj => ?_).trans ?_)
  · have hj1 : 1≤j:=(d2.mp hj).1
    have hjp : 0<(j:ℝ):=ec.mpr hj1;rw [fl]
    refine (hlip _ _ (by positivity) (b3 (e5.mpr (by linarith [fr hjp hy])) hjp.le)).trans ?_
    rw [show 1/(j:ℝ)*(1/(j:ℝ)-exp (-(j:ℝ)*y n)/(j:ℝ)) =
     (1-exp (-((j:ℝ)*y n)))/(j:ℝ)^2 by rw [neg_mul];field_simp]
    by_cases hgt : J0<j
    · rw [if_pos hgt]
      have hjm : 0<((j-1:ℕ):ℝ):=ec.mpr (by omega)
      have htj : 1/(j:ℝ)^2≤2*(1/((j-1:ℕ):ℝ)-1/(j:ℝ)):= by
       rw [div_sub_div _ _ hjm.ne' hjp.ne',f8 hj1,fB,
        show 2*((1*(j:ℝ)-((j:ℝ)-1)*1)/(((j:ℝ)-1)*(j:ℝ))) = 2/(((j:ℝ)-1)*(j:ℝ)) by ring,
        eI (fU hjp 2) (fr (by linarith [show (2:ℝ)≤j by exact_mod_cast (by omega : 2≤j)]) hjp)]
       have : (2:ℝ)≤(j:ℝ):= by exact_mod_cast (by omega : 2≤j)
       linarith [bX (by linarith : (j:ℝ)≤2*((j:ℝ)-1)) hjp.le, sq (j:ℝ)]
      linarith [b3 (show 1-exp (-((j:ℝ)*y n))≤1 by linarith [d3 (-((j:ℝ)*y n))])
       (ew (j:ℝ)),show 0≤3*(y n*(exp (-(j:ℝ)*y n)/(j:ℝ))) by positivity]
    · rw [if_neg hgt,eJ,e6]
      have hjy : (j:ℝ)*y n≤1:=(eH hy).mp ((eA.mpr (by omega : j≤J0)).trans (fA (by positivity)))
      have he3 : (1:ℝ)≤3*exp (-((j:ℝ)*y n)):= by
       have hm:=bX (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ)≤3)) (d3 (-1)).le
       rw [←eP,f6,fm] at hm; linarith [ei.mpr (by linarith : (-1:ℝ) ≤ -((j:ℝ)*y n))]
      have h1e : 1-exp (-((j:ℝ)*y n))≤(j:ℝ)*y n:= by linarith [eg (-((j:ℝ)*y n))]
      calc (1-exp (-((j:ℝ)*y n)))/(j:ℝ)^2
            ≤ (y n/(j:ℝ))*1:=(b3 h1e (ew _)).trans_eq (by field_simp)
       _ ≤ 3*(y n*(exp (-(j:ℝ)*y n)/(j:ℝ))) :=
        (bW he3 (by positivity)).trans_eq (by rw [neg_mul];ring)
  · rw [el,← ed,← ed,← ed]
    have hJlb : 1/(2*y n)≤(J0:ℝ):= by
     linarith [eN (1/y n),(one_le_div (by linarith)).mpr
      (by linarith : 2*y n≤1),show 1/y n=2*(1/(2*y n)) by field_simp]
    refine eM (bW (bW (ck n hy) hy.le) (by norm_num)) ?_
    exact (bW ((cn J0 n hJ0).trans (bY (by positivity) hJlb)) eV.le).trans_eq (by field_simp;ring)
 have hall:=(htE.add hsR).add heL;rw [e6,e6] at hall
 refine hall.congr fun n => ?_
 rw [←add_assoc,← el,add_right_comm _ (log (y n)),← el]
 exact congrArg (· + log (y n)) (d5 rfl fun _ _=> by ring)
private lemma ct {ε : ℝ} (hε : 0 < ε) {j : ℕ} (hj : 1 ≤ j) :
  |(1 - exp (-ε) ^ (j + 1)) / (1 - exp (-ε) ^ j) - 1 - 1 / (j : ℝ)| ≤ 2 * ε := by
 set q:=exp (-ε);have hjp : 0<(j:ℝ):=ec.mpr hj;have hqz : 0<q:=d3 _
 have hq1 : q<1:=d9.mpr (by linarith)
 have hqj : 0<1-q^j:=eK.mpr (ex hqz.le hq1 (by omega))
 have hrew : (1-q^(j+1))/(1-q^j)-1=q^j*(1-q)/(1-q^j):= by
  have : 1-q^j≠0:=hqj.ne';rw [pow_succ];field_simp;ring
 have hqje : q^j=exp (-((j:ℝ)*ε)):= by dsimp only [q];rw [←ea];congr 1;ring
 rw [hrew];refine gj.mpr ⟨?_,?_⟩
 · by_cases hjε : (j:ℝ)*ε≤1
   · have hε1 : ε≤1:=(fa hε.le (Nat.one_le_cast.mpr hj)).trans hjε
     have hεq : 0≤ε-ε^2/2:= by
      have : ε^2≤ε:= by rw [sq];exact b4 hε.le hε1
      linarith
     have hnM : (1-(j:ℝ)*ε)*(ε-ε^2/2)≤q^j*(1-q):= by
      rw [hqje]; exact em (by linarith [eg (-((j:ℝ)*ε))]) (by linarith [cd hε.le]) hεq (d3 _).le
     have hlb : (1-(j:ℝ)*ε)*(1-ε/2)/(j:ℝ)≤q^j*(1-q)/(1-q^j):= by
      rw [show (1-(j:ℝ)*ε)*(1-ε/2)/(j:ℝ) = (1-(j:ℝ)*ε)*(ε-ε^2/2)/((j:ℝ)*ε) by field_simp]
      exact fE (d7 (eL hqz.le j) (by linarith)) hnM hqj (by rw [hqje];linarith [eg (-((j:ℝ)*ε))])
     have h1j : (1:ℝ)≤j:=Nat.one_le_cast.mpr hj
     have h2j : ε/(2*(j:ℝ))≤ε/2 := bZ hε.le eV (by linarith)
     linarith [ew ε,show (1-(j:ℝ)*ε)*(1-ε/2)/(j:ℝ)-1/(j:ℝ) =
      -ε-ε/(2*(j:ℝ))+ε^2/2 by field_simp;ring]
   · have hnn : 0≤q^j*(1-q)/(1-q^j) := fh (d7 (eL hqz.le j) (by linarith)) hqj.le
     linarith [(fd hjp).mpr (by linarith : 1≤ε*(j:ℝ))]
 · have hle : q^j*(1-q)/(1-q^j)≤1/(j:ℝ):= by
    rw [eI hqj hjp,eY];linarith [cp hqz.le hq1.le j]
   linarith
private lemma cu
  (hyp : ∀ᶠ n in atTop, 0 < saddleScale n * ((cutoffMult n + 1 : ℕ) : ℝ))
  (hyt : Tendsto (fun n => saddleScale n * ((cutoffMult n + 1 : ℕ) : ℝ)) atTop (nhds 0))
  (he0 : Tendsto (fun n : ℕ =>
  exp (-(n : ℝ) * (saddleScale n * ((cutoffMult n + 1 : ℕ) : ℝ)))) atTop (nhds 0)) :
  Tendsto (fun n : ℕ => upperTailLogFactor n - (Icc 1 n).sum (fun j =>
  log (1 + exp (-(j : ℝ) * (saddleScale n * ((cutoffMult n + 1 : ℕ) : ℝ))) / (j : ℝ))))
  atTop (nhds 1) := by
 set y:ℕ → ℝ:= fun n=>saddleScale n*((cutoffMult n+1:ℕ):ℝ)
 have hmA : Tendsto (fun n:ℕ=>y n*exp (-y n)/(1-exp (-y n))) atTop (nhds 1):= by
  have hd : HasDerivAt (fun t : ℝ => -exp (-t)) 1 0 := (f5 (0:ℝ)).exp.neg.congr_deriv (by simp)
  have hs:=(hd.tendsto_slope_zero_right.comp (b6 hyt hyp)).inv₀ one_ne_zero
  have hyn:=hyt.neg;rw [neg_zero] at hyn
  have he : Tendsto (fun n:ℕ=>exp (-y n)) atTop (nhds 1):= by
   have h:=(continuous_exp.tendsto 0).comp hyn;rwa [fm] at h
  have hse:=hs.mul he;rw [inv_one,eY] at hse;refine hse.congr' ?_
  filter_upwards [hyp] with n hy
  simp only [Function.comp_apply,fb,neg_zero,fm,gH,sub_neg_eq_add, inv_mul_eq_div,inv_div]
  rw [add_comm (-exp (-y n)) 1,← sub_eq_add_neg,div_mul_eq_mul_div]
 have hgM : Tendsto (fun n:ℕ=>(Icc 1 n).sum (fun j=>y n*exp (-(j:ℝ)*y n))) atTop (nhds 1):= by
  have h1e:=(tendsto_const_nhds (x:=(1:ℝ))).sub he0;rw [sub_zero] at h1e
  have hm1:=hmA.mul h1e;rw [eO] at hm1;refine hm1.congr' ?_
  filter_upwards [hyp] with n hy
  rw [←ed,cl n hy];ring
 suffices hdF : Tendsto (fun n : ℕ =>
  (upperTailLogFactor n-(Icc 1 n).sum (fun j=>log (1+exp (-(j:ℝ)*y n)/(j:ℝ)))) -
   (Icc 1 n).sum (fun j=>y n*exp (-(j:ℝ)*y n))) atTop (nhds 0) by
  have hdg:=hdF.add hgM;rw [gH] at hdg; exact hdg.congr fun _=> by ring
 have hεy : Tendsto (fun n:ℕ=>2*saddleScale n/y n) atTop (nhds 0) :=
  ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop
   (en.comp ((tendsto_add_atTop_nat 1).comp cc))).congr' (by
   filter_upwards [b9] with n hε;simp only [y,Function.comp_apply];field_simp)
 refine eb ?_ (by simpa using
  ((cr hyp hyt eV).add (hyt.const_mul 9)).add hεy)
 filter_upwards [b9,hyp,cc.eventually_ge_atTop 1,
  hyt.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with n hε hy hM1 hY
 have hy0 : 0<y n:=hy;have hy1 : y n<1/4:=hY;let ε:=saddleScale n
 have h2ε : 2*ε≤y n:= by
  have h2 : (2:ℝ)≤((cutoffMult n+1:ℕ):ℝ):= by exact_mod_cast Nat.succ_le_succ hM1
  linarith [bW h2 hε.le]
 set q:=exp (-ε);have hq1 : q<1:=d9.mpr (by linarith)
 have h2ε : 2*ε≤y n:= by
  simpa [y,mul_comm] using bX
   (by exact_mod_cast Nat.succ_le_succ hM1 : (2:ℝ)≤((cutoffMult n+1:ℕ):ℝ)) hε.le
 have hBq : upperTailLogFactor n - (Icc 1 n).sum (fun j=>log (1+exp (-(j:ℝ)*y n)/(j:ℝ))) =
  (Icc 1 n).sum (fun j=>log (1+exp (-(j:ℝ)*y n) * (1-exp (-y n)+((1-q^(j+1))/(1-q^j)-1-1/(j:ℝ))) /
   (1+exp (-(j:ℝ)*y n)/(j:ℝ)))):= by
  rw [upperTailLogFactor,ch,← eu]; refine d5 rfl fun j hj => ?_
  have hj1 : 1≤j:=(d2.mp hj).1;have hjp : 0<(j:ℝ):=ec.mpr hj1
  have hqj1 : 0<1-q^j:=eK.mpr (ex (d3 _).le hq1 (by omega))
  have hqj2 : 0<1-q^(j+1):=eK.mpr (ex (d3 _).le hq1 (by omega))
  have hpf : partPartitionFn n (j+1)*(1-q^(j+1)) = (1+exp (-(j:ℝ)*y n)/(j:ℝ))*(1+exp (-(j:ℝ)*y n) *
    (1-exp (-y n)+((1-q^(j+1))/(1-q^j)-1-1/(j:ℝ))) /
    (1+exp (-(j:ℝ)*y n)/(j:ℝ))):= by
   change ((1-q^((j+1)*(cutoffMult n+1)))/(1-q^(j+1)) +
    q^(j*(cutoffMult n+1))/(1-q^j))*(1-q^(j+1))=_
   rw [show q^(j*(cutoffMult n+1))=exp (-(j:ℝ)*y n) by
    simp only [q,y,← ea];congr 1;push_cast;ring,
    show q^((j+1)*(cutoffMult n+1))=exp (-(j:ℝ)*y n)*exp (-y n) by
     simp only [q,y,← ea,← eP];congr 1;push_cast;ring]
   have : 1-q^(j+1)≠0:=hqj2.ne';have : 1-q^j≠0:=hqj1.ne';field_simp;ring
  have hp1 : 0<1+exp (-(j:ℝ)*y n)/(j:ℝ):= by positivity
  have hpS:=zero_lt_one.trans_le (cq (n:=n) (k:=j+1) (by omega) hε)
  rw [hpf,log_mul hp1.ne' (pos_of_mul_pos_right (hpf ▸ hpS) hp1.le).ne'];ring
 rw [hBq,← eu]
 refine (norm_sum_le _ _).trans ((sum_le_sum (s:=Icc (1:ℕ) n) (g:= fun j : ℕ =>
  y n*(exp (-(j:ℝ)*(2*y n))/(j:ℝ)) +
   9*y n^2*exp (-(j:ℝ)*y n)+2*ε*exp (-(j:ℝ)*y n)) fun j hj => ?_).trans ?_)
 · have hjp : 0<(j:ℝ):=ec.mpr (d2.mp hj).1
   set ej:=exp (-(j:ℝ)*y n);set dj:=(1-q^(j+1))/(1-q^j)-1-1/(j:ℝ)
   set wj:=ej*(1-exp (-y n)+dj)/(1+ej/(j:ℝ));have hej0 : 0<ej:=d3 _
   have hej1 : ej≤1:=e5.mpr (by linarith [fr hjp hy])
   have hd1 : 1≤1+ej/(j:ℝ):= by linarith [gG hej0 hjp]
   have hδ : |dj| ≤ 2*ε:=ct hε (d2.mp hj).1; have heY : 0≤1-exp (-y n) ∧ 1-exp (-y n)≤y n :=
    ⟨by linarith [e5.mpr (by linarith : -y n≤0)], by linarith [eg (-y n)]⟩
   have hw2 : |wj| ≤ 2*y n*ej:= by
    rw [abs_div,fs,eR hej0,eR (zero_lt_one.trans_le hd1)]
    have hn:=e7 (1-exp (-y n)) dj;rw [d6 heY.1] at hn
    have hnM : |1-exp (-y n)+dj| ≤ 2*y n:= by linarith
    exact (gW (by positivity) hd1).trans (by linarith [bW hnM hej0.le])
   have hll:=ce (w:=wj) (hw2.trans (by linarith [b4 (d7 eV.le hy.le) hej1]))
   have hwQ : 2*wj^2≤8*y n^2*ej:= by
    have h1 : wj^2≤4*y n^2*ej^2 := (sq_abs wj ▸ b5 (fu _) hw2 2).trans_eq (by ring)
    linarith [bW (by rw [sq];exact b4 hej0.le hej1 : ej^2≤ej) (ew (y n))]
   have h1ey : |1-exp (-y n)-y n| ≤ y n^2:=gj.mpr
    ⟨by linarith [cd hy.le,ew (y n)],by linarith [heY.2,ew (y n)]⟩
   have hsp : wj-y n*ej=ej*(1-exp (-y n)-y n+dj)/(1+ej/(j:ℝ)) -
    y n*(ej^2/((j:ℝ)*(1+ej/(j:ℝ)))):= by dsimp only [wj];field_simp;ring
   have ht1 : |ej*(1-exp (-y n)-y n+dj)/(1+ej/(j:ℝ))| ≤ y n^2*ej+2*ε*ej:= by
    rw [abs_div,fs,eR hej0,eR (zero_lt_one.trans_le hd1)]
    have hm:=bW ((e7 _ _).trans (eM h1ey hδ)) hej0.le
    exact (gW (by positivity) hd1).trans (by linarith)
   have ht2 : |y n*(ej^2/((j:ℝ)*(1+ej/(j:ℝ))))| ≤ y n*(exp (-(j:ℝ)*(2*y n))/(j:ℝ)):= by
    rw [d6 (by positivity),
     show ej^2=exp (-(j:ℝ)*(2*y n)) by simp only [ej,sq,← eP];congr 1;ring]
    exact bW (bZ (d3 _).le hjp (le_mul_of_one_le_right hjp.le hd1)) hy.le
   rw [fl,show log (1+wj)-y n*ej=(log (1+wj)-wj)+(wj-y n*ej) by ring]
   have htr2:=abs_sub (ej*(1-exp (-y n)-y n+dj)/(1+ej/(j:ℝ))) (y n*(ej^2/((j:ℝ)*(1+ej/(j:ℝ)))))
   rw [←hsp] at htr2;linarith [e7 (log (1+wj)-wj) (wj-y n*ej)]
 · rw [el,el,← ed,← ed,← ed]
   have hg:=cm n hy0;have h2:=ck n (fr eV hy0);simp only [neg_mul] at hg h2 ⊢
   refine eM (eM ((bW h2 hy0.le).trans_eq (by dsimp only [y];push_cast;ring))
    ((bW hg (by positivity)).trans_eq (by have:=hy0.ne';field_simp)))
    ((bW hg (by positivity)).trans_eq (by dsimp only [y,ε];push_cast;field_simp))
private lemma cv :
    Tendsto (fun n : ℕ =>
      upperTailLogFactor n + log (saddleScale n * (cutoffMult n : ℝ)))
      atTop (nhds (1 - eulerMascheroniConstant)) := by
 set y:ℕ → ℝ:= fun n=>saddleScale n*((cutoffMult n+1:ℕ):ℝ)
 have hεp:=b9;have hMt:=cc
 have hyp : ∀ᶠ n in atTop,0<y n:= by
  filter_upwards [hεp] with n hε;exact fr hε (by positivity)
 have hyt : Tendsto y atTop (nhds 0):= by
  have hMj:=(ca (by norm_num : (0:ℝ)<1/4)).add b8
  rw [e6] at hMj;refine eb ?_ hMj
  filter_upwards [hεp] with n hε
  rw [ey (fr hε (by positivity)).le]
  have hpr : saddleScale n*saddleScale n^(-(3/4:ℝ))=saddleScale n^(1/4:ℝ):= by
   have h:=(eZ hε (1:ℝ) (-(3/4:ℝ))).symm;rw [rpow_one] at h;exact h.trans (by norm_num)
  calc y n=saddleScale n*(cutoffMult n:ℝ)+saddleScale n:= by
        simp only [y];push_cast;ring
   _ ≤ saddleScale n^(1/4:ℝ)+saddleScale n:= by
    rw [←hpr];have hfl : (cutoffMult n:ℝ)≤saddleScale n^(-(3/4:ℝ)) := fA (by positivity)
    linarith [bW hfl hε.le]
 have htL : Tendsto (fun n:ℕ=>exp (-(n:ℝ)*y n)/y n) atTop (nhds 0):= by
  have hc : 0<π/√6:= by positivity
  have hsq : Tendsto (fun n:ℕ=>π/√6*√(n:ℝ)) atTop atTop :=
   (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).congr
    fun x=>(fN x).symm).comp en).const_mul_atTop hc
  have hs:=((eF 2).comp hsq).const_mul ((6/π)/(π/√6)^2); rw [eJ] at hs
  refine eb ?_ (hs.congr fun n=> by
   simp only [Function.comp_apply,f3,fT (ef n)]
   rw [←ez,← ez,div_mul_cancel₀ _ (gg 2 hc.ne'),ez])
  filter_upwards [d1 1,hεp] with n hn hε
  have hnp : 0<(n:ℝ):=ec.mpr hn; have h6n : 0<6*(n:ℝ):= by positivity
  have hyg : saddleScale n≤y n := le_mul_of_one_le_right hε.le (by exact_mod_cast fO (cutoffMult n))
  have hεl : π/(6*(n:ℝ))≤saddleScale n:=bZ f0.le (fy.mpr h6n) (by
   have h1n : (1:ℝ)≤n:=Nat.one_le_cast.mpr hn; have h16 : (1:ℝ)≤6*(n:ℝ):= by linarith
   exact (fZ (by rw [sq];exact fa h6n.le h16)).trans_eq (gY h6n.le))
  have hny : π/√6*√(n:ℝ)≤(n:ℝ)*y n := (show π/√6*√(n:ℝ)=(n:ℝ)*saddleScale n by
   simp only [saddleScale,gQ (by norm_num : (0:ℝ)≤6)]
   have : √(n:ℝ)≠0:=(fy.mpr hnp).ne'
   field_simp;rw [fT hnp.le]).trans_le (bW hyg hnp.le)
  rw [ey (fh (d3 _).le (hε.trans_le hyg).le)]; have hnG : -(n:ℝ)*y n ≤ -(π/√6*√(n:ℝ)):= by linarith
  exact (fE (d3 _).le (ei.mpr hnG) (by positivity) (hεl.trans hyg)).trans_eq
   (by have:=f0.ne';field_simp)
 have he0 : Tendsto (fun n:ℕ=>exp (-(n:ℝ)*y n)) atTop (nhds 0):= by
  have hm:=htL.mul hyt;rw [eJ] at hm
  exact hm.congr' (by filter_upwards [hyp] with n hy;exact div_mul_cancel₀ _ hy.ne')
 have hlR : Tendsto (fun n:ℕ=>log (saddleScale n*(cutoffMult n:ℝ))-log (y n)) atTop (nhds 0):= by
  have hinv : Tendsto (fun n:ℕ=>(1:ℝ)-1/((cutoffMult n+1:ℕ):ℝ)) atTop (nhds 1):= by
   simpa using fo.sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (en.comp ((tendsto_add_atTop_nat 1).comp hMt)))
  have hr : Tendsto (fun n:ℕ=>(cutoffMult n:ℝ)/((cutoffMult n+1:ℕ):ℝ))
   atTop (nhds 1):=hinv.congr fun n=> by push_cast;field_simp;ring
  have hrl:=hr.log one_ne_zero;rw [log_one] at hrl;refine hrl.congr' ?_
  filter_upwards [hεp,hMt.eventually_ge_atTop 1] with n hε hM1
  rw [←gZ (fr hε (ec.mpr hM1)).ne' (fr hε (by positivity)).ne']
  congr 1;have:=hε.ne';field_simp
 have hc:=((cs hyp hyt htL).add (cu hyp hyt he0)).add hlR
 rw [show -eulerMascheroniConstant+1+0=1-eulerMascheroniConstant by ring] at hc
 exact hc.congr fun n=> by ring
private lemma cw {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    |s.prod (fun i => 1 - a i) - s.prod (fun i => 1 - b i)| ≤
      s.sum (fun i => |a i - b i|) := by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert j t hj ih =>
  rw [prod_insert hj,prod_insert hj,sum_insert hj,
   show (1-a j)*t.prod (fun i=>1-a i)-(1-b j)*t.prod (fun i=>1-b i) =
    (b j-a j)*t.prod (fun i=>1-a i) + (1-b j)*(t.prod (fun i=>1-a i)-t.prod (fun i=>1-b i)) by ring]
  have hpa : 0≤t.prod (fun i=>1-a i) := gf fun i hi=>eE.mpr (ha1 i (mem_insert_of_mem hi))
  refine (e7 _ _).trans (eM ?_ ?_)
  · rw [fs,f7,d6 hpa]
    exact b4 (fu _) (gV (fun i hi=>eE.mpr (ha1 i (mem_insert_of_mem hi)))
     fun i hi=>sub_le_self _ (ha0 i (mem_insert_of_mem hi)))
  · rw [fs,d6 (eE.mpr (hb1 j (mem_insert_self j t)))]
    exact (e4 (fu _) (sub_le_self _ (hb0 j (mem_insert_self j t)))).trans
     (ih (fun i hi=>ha0 i (mem_insert_of_mem hi)) (fun i hi=>ha1 i (mem_insert_of_mem hi))
      (fun i hi=>hb0 i (mem_insert_of_mem hi)) (fun i hi=>hb1 i (mem_insert_of_mem hi)))
private lemma cx : ∃ u0 ∈ Set.Ioo (1 : ℝ) 2,
  (∀ u : ℝ, 0 < u → u ≤ u0 → exp u ≤ 1 + 2 * u) ∧
  (∀ u : ℝ, u0 ≤ u → 1 + 2 * u ≤ exp u) := by
 let φ:ℝ → ℝ:= fun u=>exp u-1-2*u
 have hφ1 : φ 1<0:= by dsimp only [φ];linarith [exp_one_lt_d9]
 have hφ2 : 0<φ 2:= by
  have he1 : (2.7:ℝ)≤exp 1:=dY (by norm_num) exp_one_gt_d9.le
  have he2 : (2.7:ℝ)^2≤exp 2:= by
   rw [show (2:ℝ)=1+1 by norm_num,eP,sq]
   exact em he1 he1 (by norm_num) (d3 1).le
  dsimp only [φ];linarith
 rcases intermediate_value_Icc (by norm_num) (by fun_prop) ⟨hφ1.le,hφ2.le⟩ with ⟨u0,hu0,hφ0⟩
 have hUo : u0∈Set.Ioo (1:ℝ) 2:=⟨lt_of_le_of_ne hu0.1 fun e=> by subst e;linarith,
  lt_of_le_of_ne hu0.2 fun e=> by subst e;linarith⟩
 have hdφ : ∀ u:ℝ,HasDerivAt φ (exp u-2) u:= fun u =>
  (((ft u).sub_const 1).sub ((et u).const_mul 2)).congr_deriv (by ring)
 have hiC : MonotoneOn φ (Set.Ici (log 2)):=eC (gB _)
  (by fun_prop) (fun u _=>(hdφ u).differentiableAt.differentiableWithinAt) fun u hu=> by
   rw [gO] at hu;rw [(hdφ u).deriv];linarith [exp_log eV ▸ exp_lt_exp.mpr hu]
 have hdC : AntitoneOn φ (Set.Iic (log 2)):=gq (convex_Iic _)
  (by fun_prop) (fun u _=>(hdφ u).differentiableAt.differentiableWithinAt) fun u hu=> by
   rw [interior_Iic] at hu;rw [(hdφ u).deriv];linarith [exp_log eV ▸ exp_lt_exp.mpr hu]
 have hl2 : log 2≤u0 :=
  ((log_lt_iff_lt_exp eV).mpr (by linarith [exp_one_gt_d9])).le.trans hUo.1.le
 refine ⟨u0,hUo,fun u hup hle => ?_,fun u hge => ?_⟩
 · by_cases hul : u≤log 2
   · have h:=hdC (log_nonneg (by norm_num) : (0:ℝ)≤log 2) hul hup.le
     dsimp only [φ] at h ⊢;norm_num at h;linarith
   · have h:=hiC (le_of_not_ge hul) hl2 hle;dsimp only [φ] at h hφ0;linarith
 · have h:=hiC hl2 (hl2.trans hge) hge;dsimp only [φ] at h hφ0;linarith
private lemma cy {h : ℝ} (hh : 0 < h) (M : ℕ) :
  |h * (Icc 1 M).sum (fun m => bR ((m : ℝ) * h)) -
  ∫ x in (0 : ℝ)..((M : ℝ) * h), bR x| ≤ 4 * h := by
 rcases cx with ⟨u0,hu0,hLu,hGu⟩;have hUp : 0<u0:=zero_lt_one.trans hu0.1;set x0:ℝ:=1/√u0
 have hXp : 0<x0:= by positivity
 have hX2 : x0^2=1/u0:= by simp only [x0,div_pow,one_pow,fT hUp.le]
 have hdM : ∀ x:ℝ,0<x → HasDerivAt bR
  (exp (-(1/x^2))*(exp (1/x^2)-(1+2*(1/x^2)))) x:= fun x hx=> by
  have hdi : HasDerivAt (fun t:ℝ=>1/t^2) (-2/x^3) x :=
   (((eX 2 x).inv (gg 2 hx.ne')).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds hx] with t _;simp [one_div])).congr_deriv
    (by field_simp;ring)
  refine (((et x).mul (hdi.neg.exp.const_sub 1)).congr_of_eventuallyEq
   (by filter_upwards [lt_mem_nhds hx] with t ht;simp [bR,ht.ne'])).congr_deriv ?_
  have he : exp (-(1/x^2))*exp (1/x^2)=1:= by rw [←eP,fJ,fm]
  have:=hx.ne';simp only [id,Pi.neg_apply,go,he];field_simp;ring
 have hiC : MonotoneOn bR (Set.Icc 0 x0) :=
  eC (convex_Icc 0 x0) (bT.mono fun _ hx=>hx.1)
   (fun x hx=> by
    rw [interior_Icc] at hx;exact (hdM x hx.1).differentiableAt.differentiableWithinAt)
   fun x hx=> by
    rw [interior_Icc] at hx;rw [(hdM x hx.1).deriv]
    refine d7 (d3 _).le (eE.mpr (hGu _ ((eH (fU hx.1 2)).mpr ?_)))
    have hm:=bW ((b5 hx.1.le hx.2.le 2).trans_eq hX2) hUp.le; rwa [mul_one_div_cancel hUp.ne'] at hm
 have hdC : AntitoneOn bR (Set.Ici x0) := gq (gB x0)
  (bT.mono fun _ (hx : x0≤_)=>hXp.le.trans hx)
  (fun x hx=> by
   rw [gO] at hx
   exact (hdM x (hXp.trans hx)).differentiableAt.differentiableWithinAt)
  fun x hx=> by
   rw [gO] at hx;have hxp : 0<x:=hXp.trans hx;rw [(hdM x hxp).deriv]
   refine gJ (d3 _).le (sub_nonpos.mpr (hLu _ (by positivity) ((fd (fU hxp 2)).mpr ?_)))
   have hm:=bW (hX2.symm.trans_le (b5 hXp.le hx.le 2)) hUp.le
   rwa [mul_one_div_cancel hUp.ne'] at hm
 have hci : ∀ a b:ℝ,0≤a → a≤b →
  IntervalIntegrable bR MeasureTheory.volume a b:= fun a b ha hab =>
  (bT.mono fun x hx=> by
   rw [ev hab] at hx;exact ha.trans hx.1).intervalIntegrable
 have hsp : (∫ x in (0:ℝ)..((M:ℝ)*h),bR x)=(Icc 1 M).sum fun m =>
  ∫ x in (((m-1:ℕ):ℝ)*h)..((m:ℝ)*h),bR x:= by
  induction M with
  | zero=>simp
  | succ k ih =>
   rw [sum_Icc_succ_top (by omega),← ih,fL]
   have hkh : 0≤(k:ℝ)*h:= by positivity
   exact (er (hci _ _ le_rfl hkh) (hci _ _ hkh (bX (eA.mpr (by omega)) hh.le))).symm
 set m0:ℕ:=Nat.floor (x0/h)
 let v:ℕ → ℝ:= fun m =>
  if m≤m0 then bR ((m:ℝ)*h)-bR (((m-1:ℕ):ℝ)*h)
  else if m=m0+1 then 2
  else bR (((m-1:ℕ):ℝ)*h)-bR ((m:ℝ)*h)
 rw [hsp,ed,← eu]
 refine (fK _ _).trans ((sum_le_sum (g:= fun m=>h*v m) fun m hm => ?_).trans ?_)
 · have hm1 : 1≤m:=(d2.mp hm).1
   set a:=((m-1:ℕ):ℝ)*h;set b:=(m:ℝ)*h; have ha0 : 0≤a:= by positivity
   have hab : a≤b:=bX (eA.mpr (by omega)) hh.le
   have hba : b-a=h:= by simp only [a,b,f8 hm1,fB];ring
   have hbd : ∀ C:ℝ,(∀ x∈Set.Icc a b,|bR b-bR x| ≤ C) →
    |h*bR b - ∫ x in a..b,bR x| ≤ h*C:= fun C hC=> by
    rw [show h*bR b-(∫ x in a..b,bR x) =
     ∫ x in a..b,(bR b-bR x) by
     rw [f4 eQ (hci a b ha0 hab),integral_const,fb,hba]]
    refine (abs_integral_le_integral_abs hab).trans ((fk hab
     ((fp.sub (bT.mono fun x hx=> by
      rw [ev hab] at hx;exact ha0.trans hx.1)).abs.intervalIntegrable)
     eQ hC).trans_eq ?_)
    rw [integral_const,fb,hba]
   dsimp only [v];split_ifs with h1 h2
   · have hbx : b≤x0 := (eH hh).mp ((eA.mpr h1).trans (fA (by positivity)))
     refine hbd _ fun x hx => ?_
     have hxb:=hiC ⟨ha0.trans hx.1,hx.2.trans hbx⟩ ⟨ha0.trans hab,hbx⟩ hx.2
     have hax:=hiC ⟨ha0,hab.trans hbx⟩ ⟨ha0.trans hx.1,hx.2.trans hbx⟩ hx.1
     rw [d6 (by linarith)];linarith
   · refine hbd 2 fun x hx => ?_
     have hb1:=bS (ha0.trans hab);have hx1:=bS (ha0.trans hx.1)
     exact gj.mpr ⟨by linarith,by linarith⟩
   · have hax : x0≤a:= by
      have hm0 : (m0:ℝ)+1≤((m-1:ℕ):ℝ):= by exact_mod_cast (by omega : m0+1≤m-1)
      linarith [(div_lt_iff₀ hh).mp (eN (x0/h)),bX hm0 hh.le]
     refine hbd _ fun x hx => ?_
     have hxb:=hdC (hax.trans hx.1) (hax.trans hab) hx.2;have hax':=hdC hax (hax.trans hx.1) hx.1
     rw [gC (by linarith)];linarith
 · rw [←ed]
   have hgen : ∀ K:ℕ,(Icc 1 K).sum v≤ if K≤m0 then bR ((K:ℝ)*h)
    else if K=m0+1 then 3 else 4-bR ((K:ℝ)*h):= fun K=> by
    induction K with
    | zero=>simp [bR]
    | succ k ih =>
     rw [sum_Icc_succ_top (by omega),fL]
     have hbk:=bS (d7 (ef k) hh.le); have hbk1:=bS (d7 (ef (k+1)) hh.le);by_cases h1 : k+1≤m0
     · rw [if_pos h1,if_pos h1];rw [if_pos (by omega)] at ih;linarith
     · rw [if_neg h1,if_neg h1]
       by_cases h2 : k+1=m0+1
       · rw [if_pos h2,if_pos h2];rw [if_pos (by omega)] at ih;linarith
       · rw [if_neg h2,if_neg h2]
         by_cases h3 : k=m0+1
         · rw [if_neg (by omega),if_pos h3] at ih;linarith
         · rw [if_neg (by omega),if_neg h3] at ih;linarith
   have hv:=hgen M;have hbM:=bS (d7 (ef M) hh.le)
   have hv4 : (Icc 1 M).sum v≤4:= by split_ifs at hv <;> linarith
   exact (bW hv4 hh.le).trans_eq (e9 h 4)
private lemma cz {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m)
  (hm1 : ((m + 1 : ℕ) : ℝ) * ε ≤ 1 / 2) :
  |(exp (-ε) ^ (2 * m) / (1 - exp (-ε) ^ m) -
  exp (-ε) ^ (2 * (m + 1)) / (1 - exp (-ε) ^ (m + 1))) -
  1 / (ε * (m : ℝ) * ((m + 1 : ℕ) : ℝ))| ≤ 2 * ε := by
 have hmp : 0<(m:ℝ):=ec.mpr hm
 let rf:ℝ → ℝ:= fun x=>exp (-(2*x))/(1-exp (-x))-x⁻¹
 have hdR : ∀ x:ℝ,0<x → HasDerivAt rf
  (1/x^2-exp (-(2*x))*(2-exp (-x))/(1-exp (-x))^2) x:= fun x hx0=> by
  have hS : 0<1-exp (-x):=eK.mpr (d9.mpr (by linarith))
  refine (((((et x).const_mul 2).neg.exp).div
   ((f5 x).exp.const_sub 1) hS.ne').sub (hasDerivAt_inv hx0.ne')).congr_deriv ?_
  have : 1-exp (-x)≠0:=hS.ne';have : x≠0:=hx0.ne';field_simp;simp only [id,Pi.neg_apply];ring
 have hlip : ∀ x:ℝ,0<x → x≤1/2 → |deriv rf x| ≤ 2:= fun x hx0 hx1=> by
  have hS : 0<1-exp (-x):=eK.mpr (d9.mpr (by linarith))
  rw [(hdR x hx0).deriv,show 1/x^2-exp (-(2*x))*(2-exp (-x)) /
   (1-exp (-x))^2=(1/x^2-exp (-x)/(1-exp (-x))^2)+exp (-x) by
   rw [show exp (-(2*x))=exp (-x)^2 by rw [sq,← eP];congr 1;ring]
   have : 1-exp (-x)≠0:=hS.ne'
   field_simp;ring]
  set sh:=exp (x/2)-exp (-(x/2)); have hlo : x≤sh:= by linarith [aP (by linarith : 0≤x/2)]
  have hsH : 0<sh:=hx0.trans_le hlo
  have hxH : exp (-x)=exp (-(x/2))^2:= by rw [sq,← eP,show -(x/2) + -(x/2) = -x by ring]
  rw [show exp (-x)/(1-exp (-x))^2=1/sh^2 by
   rw [div_eq_div_iff (gg 2 hS.ne') (gg 2 hsH.ne'),eY,
    show exp (-x)*sh^2=(exp (-(x/2))*sh)^2 by rw [f3,← hxH]]
   exact congrArg (· ^ 2) (by
    dsimp only [sh];rw [go,← eP,← eP,fJ,fm,
     show -(x/2) + -(x/2) = -x by ring])]
  have hhi : sh≤x+x^3/4:= by
   have hmo : MonotoneOn (fun u:ℝ=>2*u+2*u^3-(exp u-exp (-u)))
    (Set.Icc 0 (1/4)):=eC (convex_Icc 0 (1/4)) (by fun_prop)
    (fun _ _=>(by fun_prop : DifferentiableAt ℝ _ _).differentiableWithinAt) fun u hu=> by
     rw [interior_Icc] at hu
     have hd : HasDerivAt (fun s=>2*s+2*s^3-(exp s-exp (-s))) (2+6*u^2-(exp u+exp (-u))) u :=
      ((((et u).const_mul 2).add ((eX 3 u).const_mul 2)).sub
       ((ft u).sub (f5 u).exp)).congr_deriv (by ring)
     rw [hd.deriv]; have h1u:=bW (by linarith [eg (-u)] : 1-u≤exp (-u)) (d3 u).le
     rw [←eP,f6,fm] at h1u; have hp : 1≤(1-u)*(1+u+2*u^2):= by
      have:=d7 (ew u) (by linarith [hu.2] : 0≤1-2*u)
      linarith [show (1-u)*(1+u+2*u^2)=1+u^2*(1-2*u) by ring]
     have hp1:=bW hp (d3 u).le;rw [←ez,eO] at hp1; have hqz : 0≤1+u+2*u^2:= by linarith [hu.1,ew u]
     linarith [bX h1u hqz,cd hu.1.le,ew u]
   have h0:=hmo ⟨le_rfl,by norm_num⟩ ⟨by linarith,by linarith⟩ (by linarith : 0≤x/2)
   norm_num at h0;linarith
  have hc0 : 0≤1/x^2-1/sh^2 := eE.mpr (bY (fU hx0 2) (b5 hx0.le hlo 2))
  have hge:=bY (fU hsH 2) (b5 (by positivity) hhi 2)
  have hsub : 1/x^2-1/(x+x^3/4)^2≤1/2:= by
   rw [show 1/x^2-1/(x+x^3/4)^2=(1/2+x^2/16)/(1+x^2/4)^2 by
    field_simp;ring,eI (by positivity) eV]
   linarith [ew x,ew (x^2)]
  exact gj.mpr ⟨by linarith [d3 (-x)], by linarith [e5.mpr (by linarith : -x≤0)]⟩
 have hab : (m:ℝ)*ε≤((m+1:ℕ):ℝ)*ε := bX (eA.mpr (by omega)) hε.le
 have hmvt:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=rf) (C:=2)
  (s:=Set.Icc ((m:ℝ)*ε) (((m+1:ℕ):ℝ)*ε))
  (fun x hx=>(hdR x ((fr hmp hε).trans_le hx.1)).differentiableAt)
  (fun x hx=> by rw [fl];exact hlip x ((fr hmp hε).trans_le hx.1) (hx.2.trans hm1))
  (convex_Icc _ _) ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩
 have hqr : ∀ r:ℕ,exp (-ε)^(2*r)/(1-exp (-ε)^r) =
  exp (-(2*((r:ℝ)*ε)))/(1-exp (-((r:ℝ)*ε))):= fun r=> by
  simp only [←ea];congr 3 <;> (push_cast;ring)
 have hd : ((m:ℝ)*ε)⁻¹ - (((m+1:ℕ):ℝ)*ε)⁻¹ =
  1/(ε*(m:ℝ)*((m+1:ℕ):ℝ)):= by push_cast;field_simp;ring
 rw [show (exp (-ε)^(2*m)/(1-exp (-ε)^m) - exp (-ε)^(2*(m+1))/(1-exp (-ε)^(m+1))) -
  1/(ε*(m:ℝ)*((m+1:ℕ):ℝ)) =
  rf ((m:ℝ)*ε)-rf (((m+1:ℕ):ℝ)*ε) by dsimp only [rf];rw [hqr,hqr];linarith,
  f7]
 have hlen : ((m+1:ℕ):ℝ)*ε-(m:ℝ)*ε=ε:= by push_cast;ring
 rwa [fl,fl,hlen,eR hε] at hmvt
private lemma cA {n : ℕ} (hε : 0 < saddleScale n)
  (hy_half : saddleScale n * ((cutoffMult n + 1 : ℕ) : ℝ) ≤ 1 / 2) :
  let ε := saddleScale n
 let q:=exp (-ε)
 |lowerTailScaledMean n-ε*(Icc 1 (cutoffMult n)).sum (fun m =>
  (m:ℝ)*(1-(Icc 2 (n+1)).prod fun k=>1-(1-q^k)*q^(k*m)))| ≤
  12*(ε*(cutoffMult n:ℝ)):= by
 intro ε q;set M:=cutoffMult n;set y0:=ε*((M+1:ℕ):ℝ);have hy0p : 0<y0:=fr hε (by positivity)
 have hqz : 0<q:=d3 _;have hq1 : q<1:=d9.mpr (by linarith)
 have hsk : (Icc 2 (n+1)).sum (fun k=>(1-q^k)*(partPartitionFn n k*(1-q^k)-1))≤12*ε/y0:= by
  rw [ch]
  refine (sum_le_sum (s:=Icc 1 n) (g:= fun j:ℕ=>2*ε*exp (-(j:ℝ)*y0) +
   2*ε*y0*((j:ℝ)*exp (-(j:ℝ)*y0))) fun j hj => ?_).trans ?_
  · have hj1 : 1≤j:=(d2.mp hj).1
    have hjp : 0<(j:ℝ):=ec.mpr hj1; have h1q : 1-q^(j+1)≤2*(j:ℝ)*ε:= by
     have h1 : 1-q^(j+1)≤((j+1:ℕ):ℝ)*ε:= by
      rw [show q^(j+1)=exp (-(((j+1:ℕ):ℝ)*ε)) by
       dsimp only [q];rw [←ea];congr 1;ring]
      linarith [eg (-(((j+1:ℕ):ℝ)*ε))]
     have h1j : (1:ℝ)≤j:=Nat.one_le_cast.mpr hj1
     linarith [bX (by push_cast;linarith : ((j+1:ℕ):ℝ)≤2*j) hε.le]
    have hqj : 0<1-q^j:=eK.mpr (ex hqz.le hq1 (by omega))
    have hqj1 : 0<1-q^(j+1):=eK.mpr (ex hqz.le hq1 (by omega))
    have hpf : partPartitionFn n (j+1)*(1-q^(j+1))-1 =
     exp (-(j:ℝ)*y0)*(q^j*(1-q)/(1-q^j)+(1-exp (-y0))):= by
     change ((1-q^((j+1)*(M+1)))/(1-q^(j+1)) + q^(j*(M+1))/(1-q^j))*(1-q^(j+1))-1=_
     rw [show q^(j*(M+1))=exp (-(j:ℝ)*y0) by
      simp only [q,y0,← ea];congr 1;push_cast;ring,
      show q^((j+1)*(M+1))=exp (-(j:ℝ)*y0)*exp (-y0) by
       simp only [q,y0,← ea,← eP];congr 1;push_cast;ring,pow_succ q j]
     have : 1-q^j*q≠0:=pow_succ q j ▸ hqj1.ne';have : 1-q^j≠0:=hqj.ne';field_simp;ring
    have hzf : partPartitionFn n (j+1)*(1-q^(j+1))-1 ≤ exp (-(j:ℝ)*y0)*(1/(j:ℝ)+y0):= by
     rw [hpf]; refine bW (eM ?_ (by linarith [eg (-y0)])) (d3 _).le
     rw [eI hqj hjp,eY];linarith [cp hqz.le hq1.le j]
    exact (em h1q hzf (eE.mpr (cq (by omega) hε)) (by positivity)).trans_eq (by field_simp)
  · rw [el,← ed,← ed]
    set u:=exp (-y0);have hu0 : 0<u:=d3 _;have hu1 : u<1:=d9.mpr (by linarith)
    have h1u : y0/2≤1-u:= by
     linarith [cd hy0p.le,show y0^2≤y0*(1/2) by rw [sq];exact bW hy_half hy0p.le]
    have hs:=hasSum_coe_mul_geometric_of_norm_lt_one (by rw [ey hu0.le];exact hu1 : ‖u‖ < 1)
    have hrew : (Icc 1 n).sum (fun j=>(j:ℝ)*exp (-(j:ℝ)*y0)) =
     (Icc 1 n).sum (fun k=>(k:ℝ)*u^k):=d5 rfl fun j _=> by
     dsimp only [u];rw [←ea];congr 2;ring
    have hgs2 : (Icc 1 n).sum (fun j=>(j:ℝ)*exp (-(j:ℝ)*y0))≤4/y0^2:= by
     rw [hrew]
     refine ((sum_le_sum_of_subset_of_nonneg (t:=range (n+1))
      (fun j hj=>d8.mpr (Nat.lt_succ_of_le (d2.mp hj).2))
      fun _ _ _=> by positivity).trans
      (sum_le_hasSum _ (fun _ _=> by positivity) hs)).trans ?_
     exact (fE zero_le_one hu1.le (by positivity)
      (b5 (by linarith) h1u 2)).trans_eq (by field_simp;ring)
    have hgs1:=(cm n hy0p).trans (by rw [eI hy0p hy0p];linarith : 1/y0≤2/y0)
    exact (eM (bW hgs1 (by positivity)) (bW hgs2 (by positivity))).trans_eq (by field_simp;ring)
 change |ε*(Icc 1 M).sum (fun m=>(m:ℝ) *
  (1-(Icc 2 (n+1)).prod fun k=>1-(partPartitionFn n k)⁻¹ * q^(k*m))) -
  ε*(Icc 1 M).sum (fun m=>(m:ℝ) * (1-(Icc 2 (n+1)).prod fun k=>1-(1-q^k)*q^(k*m)))| ≤ _
 rw [←go,← eu,fs,eR hε]
 have hpm : ∀ m∈Icc 1 M,|(m:ℝ) *
  (1-(Icc 2 (n+1)).prod fun k=>1-(partPartitionFn n k)⁻¹ * q^(k*m)) -
  (m:ℝ)*(1-(Icc 2 (n+1)).prod fun k=>1-(1-q^k)*q^(k*m))| ≤ (m:ℝ)*(12*ε/y0):= fun m _=> by
  rw [←go,fs,d6 (ef m),sub_sub_sub_cancel_left]; refine bW ?_ (ef m)
  have hzk : ∀ k∈Icc 2 (n+1),0<partPartitionFn n k ∧
   (partPartitionFn n k)⁻¹ ≤ 1-q^k:= fun k hk=> by
   have hge : 1≤partPartitionFn n k*(1-q^k) := cq (d2.mp hk).1 hε
   have h1 : 0<1-q^k := eK.mpr (ex hqz.le hq1 (by have:=(d2.mp hk).1;omega))
   have hzp:=pos_of_mul_pos_left (zero_lt_one.trans_le hge) h1.le
   exact ⟨hzp,(inv_le_iff_one_le_mul₀ hzp).mpr (e9 (partPartitionFn n k) _ ▸ hge)⟩
  have ha1 : ∀ k:ℕ,(1-q^k)*q^(k*m)≤1:= fun k =>
   mul_le_one₀ (by linarith [fU hqz k]) (by positivity) (eB hqz.le hq1.le)
  refine (cw _ _ _ (fun k _=>d7 (eE.mpr (eB hqz.le hq1.le)) (by positivity)) (fun k _=>ha1 k)
   (fun k hk=>d7 (inv_nonneg.mpr (hzk k hk).1.le) (by positivity))
   (fun k hk =>
    (bX (hzk k hk).2 (by positivity)).trans (ha1 k))).trans
   ((ee fun k hk => ?_).trans hsk)
  rcases hzk k hk with ⟨hzp,hinv⟩; rw [←sub_mul,d6 (d7 (eE.mpr hinv) (by positivity))]
  refine (b4 (eE.mpr hinv) (eB hqz.le hq1.le)).trans ?_
  have : partPartitionFn n k≠0:=hzp.ne'
  rw [show 1-q^k-(partPartitionFn n k)⁻¹ =
   (partPartitionFn n k)⁻¹ * (partPartitionFn n k*(1-q^k)-1) by field_simp]
  exact bX hinv (eE.mpr (cq (d2.mp hk).1 hε))
 have hsm : (Icc 1 M).sum (fun m=>(m:ℝ))≤(M:ℝ)*((M+1:ℕ):ℝ) :=
  (ee fun m hm=>eA.mpr (Nat.le_succ_of_le (d2.mp hm).2)).trans_eq
   (by simp [sum_const,Nat.card_Icc];ring)
 have hsum_le : |(Icc 1 M).sum fun m =>
  (m:ℝ)*(1-(Icc 2 (n+1)).prod fun k=>1-(partPartitionFn n k)⁻¹ * q^(k*m)) -
   (m:ℝ)*(1-(Icc 2 (n+1)).prod fun k=>1-(1-q^k)*q^(k*m))| ≤
  (M:ℝ)*((M+1:ℕ):ℝ)*(12*ε/y0):= by
  refine ((fK _ _).trans (ee hpm)).trans ?_
  rw [←gr];exact bX hsm (by positivity)
 exact (bW hsum_le hε.le).trans_eq (by simp only [y0,ε];field_simp)
private lemma cB {n m : ℕ} (hn : 1 ≤ n) (hm2 : 2 ≤ m)
  (hε : 0 < saddleScale n) (hε1 : saddleScale n ≤ 1)
  (hmL : ((m + 1 : ℕ) : ℝ) * saddleScale n ≤ 1 / 2) :
  let ε := saddleScale n
 let q:=exp (-ε)
 ε*((m:ℝ) * |(1-(Icc 2 (n+1)).prod fun k=>1-(1-q^k)*q^(k*m)) - (1-exp (-(1/(ε*(m:ℝ)^2))))|) ≤
  9*(1/((m-1:ℕ):ℝ)-1/(m:ℝ))+10*ε^2*(m:ℝ):= by
 intro ε q;have hmp : 0<(m:ℝ):=ec.mpr (by omega);have hqz : 0<q:=d3 _
 have hq1 : q<1:=d9.mpr (by linarith)
 have hp_le : ∀ k:ℕ,(1-q^k)*q^(k*m)≤1/((m+1:ℕ):ℝ):= fun k=> by
  rw [gs,eH (by positivity)]
  have hg:=co (eL hqz.le k) (eB hqz.le hq1.le) (m+1)
  rw [fL] at hg;linarith [eL (eL hqz.le k) (m+1)]
 have h12 : 1/((m+1:ℕ):ℝ)≤1/2 := bY eV (by exact_mod_cast (by omega : 2≤m+1))
 set Sf:=(Icc 2 (n+1)).sum fun k=>(1-q^k)*q^(k*m)
 set lam:=q^(2*m)/(1-q^m)-q^(2*(m+1))/(1-q^(m+1))
 have hSL : Sf≤lam ∧ lam-Sf≤4*ε:= by
  have hgr : ∀ r:ℕ,1≤r → (Icc 2 (n+1)).sum (fun k=>q^(k*r)) =
   (q^(2*r)-q^((n+2)*r))/(1-q^r):= fun r hr=> by
   have hqr : q^r<1:=ex hqz.le hq1 (by omega)
   have h1 : (range n).sum (fun j=>q^((j+1+1)*r)) = q^(2*r)*(range n).sum (fun j=>(q^r)^j):= by
    rw [ed];exact d5 rfl fun j _=> by rw [←gs,← pow_add];congr 1;ring
   have h2 : q^(2*r)*(q^r)^n=q^((n+2)*r):= by rw [←gs,← pow_add];congr 1;ring
   rw [ch,cg,h1,geom_sum_eq hqr.ne]; have : q^r-1≠0:= by linarith
   have : 1-q^r≠0:= by linarith
   field_simp;linear_combination h2
  have hSeq : Sf=lam-(q^((n+2)*m)/(1-q^m) - q^((n+2)*(m+1))/(1-q^(m+1))):= by
   have : Sf=(Icc 2 (n+1)).sum (fun k=>q^(k*m)) - (Icc 2 (n+1)).sum (fun k=>q^(k*(m+1))):= by
    rw [←eu];exact d5 rfl fun k _=> by
     rw [sub_mul,eY,← pow_add,show k+k*m=k*(m+1) by ring]
   rw [this,hgr m (by omega),hgr (m+1) (by omega)];dsimp only [lam];ring
  have hqm : 0<1-q^m:=eK.mpr (ex hqz.le hq1 (by omega))
  have htp : q^((n+2)*(m+1))/(1-q^(m+1))≤q^((n+2)*m)/(1-q^m) := fE (by positivity)
   (eh hqz.le hq1.le (fj _ (by omega))) hqm
   (by linarith [eh hqz.le hq1.le (by omega : m≤m+1)])
  have hnn2 : 0≤q^((n+2)*(m+1))/(1-q^(m+1)) :=
   fh (by positivity) (eK.mpr (ex hqz.le hq1 (by omega))).le
  refine ⟨by linarith,(by linarith : lam-Sf≤q^((n+2)*m)/(1-q^m)).trans ?_⟩
  have hdm : ε/2≤1-q^m:= by
   linarith [cd hε.le,eh hqz.le hq1.le (by omega : 1≤m),
    show ε^2≤ε by rw [sq];exact b4 hε.le hε1]
  have hnε : 1/ε≤(((n+2)*m:ℕ):ℝ)*ε:= by
   have hnp : 0<(n:ℝ):=ec.mpr hn; have h1 : (n:ℝ)*ε=π^2/(6*ε):= by
    simp only [ε,saddleScale];field_simp;rw [fT (by positivity)]
   have h9 : (9:ℝ)≤π^2:=(by norm_num : (9:ℝ)=3^2).trans_le (b5 (by norm_num) b7.le 2)
   have h1n : 1/ε≤(n:ℝ)*ε:= by
    rw [h1,eI hε (by positivity)];linarith [bX h9 hε.le]
   refine h1n.trans ?_
   exact bX (eA.mpr ((by omega : n≤n+2).trans (Nat.le_mul_of_pos_right _ (by omega)))) hε.le
  have hs:=sum_le_exp_of_nonneg (by positivity : 0≤1/ε) 3
  simp only [fY,sum_range_zero,Nat.factorial,fB] at hs; have hsq : 1/(2*ε^2)≤exp (1/ε):= by
   linarith [show (1/ε)^2/((2:ℕ):ℝ)=1/(2*ε^2) by push_cast;field_simp,show 0≤1/ε by positivity]
  have hex2 : q^((n+2)*m)≤2*ε^2:= by
   refine (show q^((n+2)*m)≤exp (-(1/ε)) by
    dsimp only [q];rw [←ea];exact ei.mpr (by linarith)).trans ?_
   rw [gx,fg];exact (bY (by positivity) hsq).trans_eq (by field_simp)
  exact (fE (by positivity) hex2 (by linarith) hdm).trans_eq (by field_simp;ring)
 set P:=(Icc 2 (n+1)).prod fun k=>1-(1-q^k)*q^(k*m)
 have hpk_pos : ∀ k:ℕ,0<1-(1-q^k)*q^(k*m):= fun k=> by have:=hp_le k;linarith
 have hPp : 0<P:=prod_pos fun k _=>hpk_pos k
 have hbk : ∀ k:ℕ,0≤(1-q^k)*q^(k*m):= fun k =>
  d7 (eE.mpr (eB hqz.le hq1.le)) (by positivity)
 have hP1 : P≤1:=gV (fun k _=>(hpk_pos k).le) fun k _=>sub_le_self _ (hbk k)
 have hlP : |-log P-Sf| ≤ 2*(lam/((m+1:ℕ):ℝ)):= by
  have heq : -log P-Sf=(Icc 2 (n+1)).sum fun k =>
   -log (1-(1-q^k)*q^(k*m))-(1-q^k)*q^(k*m):= by
   dsimp only [P,Sf];rw [log_prod fun k _=>(hpk_pos k).ne',← sum_neg_distrib,← eu]
  rw [heq,d6 (es fun k _ =>
   (cf (hbk k) ((hp_le k).trans h12)).1)]
  refine (sum_le_sum (g:= fun k=>(1-q^k)*q^(k*m)*(2/((m+1:ℕ):ℝ))) fun k _ => ?_).trans ?_
  · refine (cf (hbk k) ((hp_le k).trans h12)).2.trans ?_
    have hm':=bW (hp_le k) (hbk k)
    rw [sq,show (1-q^k)*q^(k*m)*(2/((m+1:ℕ):ℝ)) =
     2*((1-q^k)*q^(k*m)*(1/((m+1:ℕ):ℝ))) by ring];linarith
  · rw [←gr,show Sf*(2/((m+1:ℕ):ℝ))=2*(Sf/((m+1:ℕ):ℝ)) by ring]
    exact bW (b3 hSL.1 (by positivity)) eV.le
 have hlM:=cz hε (by omega) hmL
 have hlip : |(1-P)-(1-exp (-(1/(ε*(m:ℝ)^2))))| ≤ |-log P-1/(ε*(m:ℝ)^2)| := by
  have hel (a b:ℝ) (ha : 0≤a) (hb : 0≤b) : |exp (-a)-exp (-b)| ≤ |a-b| := by
   wlog h : a≤b generalizing a b
   · rw [f7,f7 a];exact this b a hb ha (le_of_not_ge h)
   have hm:=bW (eg (a-b)) (d3 (-a)).le; rw [gu,eO,← eP,show -a+(a-b) = -b by ring] at hm
   rw [d6 (eE.mpr (ei.mpr (by linarith))), gC (by linarith)]
   linarith [e4 (eE.mpr h) (e5.mpr (by linarith : -a≤0))]
  have h1:=hel (-log P) (1/(ε*(m:ℝ)^2)) (neg_nonneg.mpr (log_nonpos hPp.le hP1)) (by positivity)
  rw [neg_neg,exp_log hPp] at h1;rwa [sub_sub_sub_cancel_left,f7]
 have htO : |-log P-1/(ε*(m:ℝ)^2)| ≤ 3/(ε*(m:ℝ)^3)+10*ε:= by
  set c1:=1/(ε*(m:ℝ)*((m+1:ℕ):ℝ)); have htr : |-log P-1/(ε*(m:ℝ)^2)| ≤
   |-log P-Sf| + |Sf-lam| + |lam-c1| + |c1-1/(ε*(m:ℝ)^2)| := by
   rw [show -log P-1/(ε*(m:ℝ)^2) = ((-log P-Sf)+(Sf-lam))+((lam-c1)+(c1-1/(ε*(m:ℝ)^2))) by ring]
   linarith [e7 ((-log P-Sf)+(Sf-lam)) ((lam-c1)+(c1-1/(ε*(m:ℝ)^2))),
    e7 (-log P-Sf) (Sf-lam),e7 (lam-c1) (c1-1/(ε*(m:ℝ)^2))]
  have hMg : (m:ℝ)≤((m+1:ℕ):ℝ):=eA.mpr (by omega)
  have hlu : lam/((m+1:ℕ):ℝ)≤1/(ε*(m:ℝ)^3)+2*ε:= by
   have h1 : lam/((m+1:ℕ):ℝ) ≤ 1/(ε*(m:ℝ)*((m+1:ℕ):ℝ)^2)+2*ε/((m+1:ℕ):ℝ) :=
    (b3 (by linarith [(gj.mp hlM).2] : lam≤c1+2*ε)
     (by positivity)).trans_eq (by dsimp only [c1];field_simp)
   refine h1.trans (eM (bY (by positivity) ?_)
    (gW (by positivity) (by exact_mod_cast (by omega : 1≤m+1))))
   rw [show ε*(m:ℝ)^3=ε*(m:ℝ)*(m:ℝ)^2 by ring];exact bW (b5 hmp.le hMg 2) (by positivity)
  have hcd : |c1-1/(ε*(m:ℝ)^2)| ≤ 1/(ε*(m:ℝ)^3):= by
   rw [show c1-1/(ε*(m:ℝ)^2) = -(1/(ε*(m:ℝ)^2*((m+1:ℕ):ℝ))) by
    dsimp only [c1];push_cast;field_simp;ring,gy,eR (by positivity)]
   exact bY (by positivity) (by
    rw [show ε*(m:ℝ)^3=ε*(m:ℝ)^2*(m:ℝ) by ring]
    exact bW hMg (by positivity))
  have hSl : |Sf-lam| ≤ 4*ε:= by
   rw [f7,d6 (eE.mpr hSL.1)];exact hSL.2
  linarith [show 2*(1/(ε*(m:ℝ)^3))+1/(ε*(m:ℝ)^3) = 3/(ε*(m:ℝ)^3) by ring]
 have htm : 3/(m:ℝ)^2≤9*(1/((m-1:ℕ):ℝ)-1/(m:ℝ)):= by
  have hjm : 0<((m-1:ℕ):ℝ):=ec.mpr (by omega)
  rw [div_sub_div _ _ hjm.ne' hmp.ne',f8 (by omega : 1≤m),fB,
   show 9*((1*(m:ℝ)-((m:ℝ)-1)*1)/(((m:ℝ)-1)*(m:ℝ))) = 9/(((m:ℝ)-1)*(m:ℝ)) by ring]
  have hm2r : (2:ℝ)≤(m:ℝ):= by exact_mod_cast hm2
  rw [eI (fU hmp 2) (fr (by linarith) hmp)]
  linarith [bX (show (m:ℝ)≤3*((m:ℝ)-1) by linarith) hmp.le,sq (m:ℝ)]
 refine ((bW (bW (hlip.trans htO) hmp.le)
  hε.le).trans_eq (show ε*((m:ℝ)*(3/(ε*(m:ℝ)^3)+10*ε)) = 3/(m:ℝ)^2+10*ε^2*(m:ℝ) by
   have : ε≠0:=hε.ne';have:=hmp.ne';field_simp)).trans (eM htm le_rfl)
private lemma cC :
    Tendsto (fun n : ℕ =>
      lowerTailScaledMean n - log (sqrt (saddleScale n) * (cutoffMult n : ℝ)))
      atTop (nhds ((1 - eulerMascheroniConstant) / 2)) := by
 have hεt:=b8;have hεp:=b9;have hε14:=ca (by norm_num : (0:ℝ)<1/4)
 set Tf:ℕ → ℝ:= fun n=>√(saddleScale n)*(cutoffMult n:ℝ)
 have hTf : Tendsto Tf atTop atTop:= by
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop (-1:ℝ)
   (cb (by norm_num : (0:ℝ)<1/4)))
  filter_upwards [hεp,hεt.eventually (gt_mem_nhds zero_lt_one)] with n hε hε1
  have hcf : saddleScale n^(-(3/4:ℝ))-1≤(cutoffMult n:ℝ):= by
   dsimp only [cutoffMult];linarith [eN (saddleScale n^(-(3/4:ℝ)))]
  have hm:=bW hcf (gM (saddleScale n)); have hpr : √(saddleScale n)*saddleScale n^(-(3/4:ℝ)) =
   saddleScale n^(-(1/4:ℝ)):= by rw [fN,← eZ hε];norm_num
  rw [go,eO,hpr] at hm;dsimp only [Tf];linarith [sqrt_le_one.mpr hε1.le]
 set rM:ℕ → ℝ:= fun n=>√(saddleScale n) *
  (Icc 1 (cutoffMult n)).sum (fun m=>bR ((m:ℝ)*√(saddleScale n)))
 have hriem : Tendsto (fun n:ℕ=>rM n-log (Tf n)) atTop (nhds ((1-eulerMascheroniConstant)/2)):= by
  rw [←gb]; have h1 : Tendsto (fun n:ℕ=>4*√(saddleScale n)) atTop (nhds 0):= by
   simpa using ((continuous_sqrt.tendsto 0).comp hεt).const_mul 4
  have h2 : Tendsto (fun n:ℕ=>2/Tf n^2) atTop (nhds 0) :=
   fo.div_atTop ((tendsto_pow_atTop (by omega : 2≠0)).comp hTf)
  refine eb ?_ (by simpa using h1.add h2)
  filter_upwards [hεp,hTf.eventually_ge_atTop 2] with n hε hT2
  have ha:=cy (fy.mpr hε) (cutoffMult n)
  rw [show (cutoffMult n:ℝ)*√(saddleScale n)=Tf n by simp [Tf,mul_comm]] at ha
  rw [fl,show rM n-log (Tf n)-(1-eulerMascheroniConstant)/2 =
   (rM n - ∫ x in (0:ℝ)..Tf n,bR x)+((∫ x in (0:ℝ)..Tf n,bR x) -
    (log (Tf n)+(1-eulerMascheroniConstant)/2)) by ring]
  linarith [bU hT2,e7 (rM n - ∫ x in (0:ℝ)..Tf n,bR x)
   ((∫ x in (0:ℝ)..Tf n,bR x)-(log (Tf n)+(1-eulerMascheroniConstant)/2))]
 suffices hdF : Tendsto (fun n:ℕ=>lowerTailScaledMean n-rM n) atTop (nhds 0) by
  simpa using hdF.add hriem
 refine eb ?_ (by simpa using hε14.const_mul 44)
 filter_upwards [d1 1,hεp,
  hεt.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)),
  hε14.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with n hn1 hε hεlt hε14_lt
 set ε:=saddleScale n;set q:=exp (-ε);set M:=cutoffMult n
 have hεM : ε*(M:ℝ)≤ε^(1/4:ℝ) := (bW (fA (by positivity)) hε.le).trans_eq (by
  have h:=(eZ hε (1:ℝ) (-(3/4:ℝ))).symm
  rw [rpow_one] at h;exact h.trans (by norm_num))
 have hy_half : ε*((M+1:ℕ):ℝ)≤1/2:= by push_cast;linarith
 set Lbe:=ε*(Icc 1 M).sum fun m =>
  (m:ℝ)*(1-(Icc 2 (n+1)).prod fun k=>1-(1-q^k)*q^(k*m))
 have hs1 : |lowerTailScaledMean n-Lbe| ≤ 12*ε^(1/4:ℝ) := (cA hε hy_half).trans (by linarith)
 set M0:ℕ:=Nat.floor (ε^(-(1/4:ℝ)))
 have h2e : (2:ℝ)≤ε^(-(1/4:ℝ)):= by
  rw [gd hε.le,fg,eH (by positivity)];linarith
 have hM0_ge2 : 2≤M0:=fG h2e
 have hreq : rM n=ε*(Icc 1 M).sum fun m =>
  (m:ℝ)*(1-exp (-(1/(ε*(m:ℝ)^2)))):= by
  change sqrt ε*(Icc 1 M).sum (fun m=>bR ((m:ℝ)*sqrt ε))=_;rw [ed,ed]; refine d5 rfl fun m hm => ?_
  have hxm : 0<(m:ℝ)*sqrt ε := fr (ec.mpr (d2.mp hm).1) (fy.mpr hε); dsimp only [bR]
  rw [if_neg hxm.ne',f3,fT hε.le,← ez,mul_left_comm (sqrt ε),
   mul_self_sqrt hε.le,e9 ((m:ℝ)^2) ε];ring
 have hs2 : |Lbe-rM n| ≤ 32*ε^(1/4:ℝ):= by
  rw [hreq];dsimp only [Lbe];rw [←go,← eu,ed]
  refine (fK _ _).trans ((sum_le_sum (g:= fun m =>
   (if m≤M0 then ε*(m:ℝ) else 0) + 9*(if M0<m then 1/((m-1:ℕ):ℝ)-1/(m:ℝ) else 0) +
    10*ε^2*(m:ℝ)) fun m hm => ?_).trans ?_)
  · rw [←go,fs,fs,eR hε,d6 (ef m)]
    by_cases hle : m≤M0
    · rw [if_pos hle,if_neg (by omega),eJ,e6]
      have hqz : 0<q:=d3 _;have hq1 : q<1:=d9.mpr (by linarith)
      have h01 : ∀ k:ℕ,0≤(1-q^k)*q^(k*m) ∧ (1-q^k)*q^(k*m)≤1 :=
       fun k=>⟨d7 (eE.mpr (eB hqz.le hq1.le)) (by positivity),
        mul_le_one₀ (by linarith [fU hqz k]) (by positivity) (eB hqz.le hq1.le)⟩
      have hp0 : 0≤(Icc 2 (n+1)).prod fun k=>1-(1-q^k)*q^(k*m) :=
       gf fun k _=> by linarith [(h01 k).2]
      have hp1 : ((Icc 2 (n+1)).prod fun k=>1-(1-q^k)*q^(k*m))≤1 :=
       gV (fun k _=> by linarith [(h01 k).2]) fun k _=> by linarith [(h01 k).1]
      have hinv0 : 0≤1/(ε*(m:ℝ)^2):= by positivity
      have he1 : exp (-(1/(ε*(m:ℝ)^2)))≤1:=e5.mpr (by linarith)
      have hab : |(1-(Icc 2 (n+1)).prod fun k=>1-(1-q^k)*q^(k*m)) -
       (1-exp (-(1/(ε*(m:ℝ)^2))))| ≤ 1 :=
       gj.mpr ⟨by linarith [d3 (-(1/(ε*(m:ℝ)^2)))],by linarith⟩
      linarith [bW (b4 (ef m) hab) hε.le,show 0≤10*ε^2*(m:ℝ) by positivity]
    · rw [if_neg hle,if_pos (by omega),gH]
      have hm1M : ((m+1:ℕ):ℝ)≤((M+1:ℕ):ℝ) := eA.mpr (Nat.succ_le_succ (d2.mp hm).2)
      exact cB hn1 (by omega) hε (by linarith) ((bX hm1M hε.le).trans (by linarith))
  · rw [el,el,← ed]
    have hb1 : (Icc 1 M).sum (fun m=> if m≤M0 then ε*(m:ℝ) else 0) ≤ 4*ε^(1/4:ℝ):= by
     have h1 : (Icc 1 M).sum (fun m=> if m≤M0 then ε*(m:ℝ) else 0) ≤
      (Icc 1 M0).sum (fun _=>ε*(M0:ℝ)):= by
      rw [←sum_filter]
      refine (eT (fun m hm=>d2.mpr ⟨(d2.mp (dZ.mp hm).1).1,(dZ.mp hm).2⟩)
       fun _ _ _=> by positivity).trans (ee fun m hm =>
        bW (eA.mpr (d2.mp hm).2) hε.le)
     simp only [fH,fP,show M0+1-1=M0 by omega,fi] at h1
     have hM0u : (M0:ℝ)≤ε^(-(1/4:ℝ)):=fA (by positivity)
     have hsq : ε*(M0:ℝ)^2≤ε^(1/2:ℝ) := (bW (b5 (by positivity) hM0u 2) hε.le).trans_eq (by
      rw [←eW (ε^_),← fC hε.le];have h:=(eZ hε (1:ℝ) (-(1/2:ℝ))).symm
      rw [rpow_one] at h;norm_num;exact h.trans (by norm_num))
     linarith [fc hε (by linarith) (by norm_num : (1/4:ℝ)≤1/2),
      show (M0:ℝ)*(ε*(M0:ℝ))=ε*(M0:ℝ)^2 by ring,
      gv hε (1/4)]
    have hb2 : 9*(Icc 1 M).sum (fun m=> if M0<m then 1/((m-1:ℕ):ℝ)-1/(m:ℝ) else 0) ≤
     18*ε^(1/4:ℝ):= by
     have hlb : (1/2)*ε^(-(1/4:ℝ))≤(M0:ℝ):= by linarith [eN (ε^(-(1/4:ℝ)))]
     exact (bW ((cn M0 M (by omega)).trans (bY (by positivity) hlb)) (by norm_num)).trans_eq
      (by rw [gd hε.le];field_simp;ring)
    have hb3 : (Icc 1 M).sum (fun m=>10*ε^2*(m:ℝ))≤10*ε^(1/4:ℝ):= by
     have h1 : (Icc 1 M).sum (fun m=>10*ε^2*(m:ℝ))≤10*(ε*(M:ℝ))^2 := (ee fun m hm=>bW
      (eA.mpr (d2.mp hm).2) (by positivity)).trans_eq
      (by simp [sum_const,Nat.card_Icc];ring)
     have h2 : (ε*(M:ℝ))^2≤ε^(1/4:ℝ) := (b5 (by positivity) hεM 2).trans
      (by rw [sq];exact b4 (by positivity) (by linarith))
     linarith
    linarith
 rw [fl,show lowerTailScaledMean n-rM n =
  (lowerTailScaledMean n-Lbe)+(Lbe-rM n) by ring]
 linarith [e7 (lowerTailScaledMean n-Lbe) (Lbe-rM n)]
private lemma cD {M : ℕ} (K : ℕ) (p : ℕ → ℕ → ℝ)
    (hp0 : ∀ k < K, ∀ m ≤ M, 0 ≤ p k m)
    (hpsum : ∀ k < K, (range (M + 1)).sum (fun m => p k m) ≤ 1)
    (S : Finset ℕ) (hSM : ∀ m ∈ S, m ≤ M)
    (u : ℕ → ℝ) (hu : ∀ m ∈ S, 0 ≤ u m) :
    let Ω : Finset (Fin K → ℕ) := Fintype.piFinset (fun _ : Fin K => range (M + 2))
    let wt : (Fin K → ℕ) → ℝ := fun g =>
      (Finset.univ : Finset (Fin K)).prod fun i =>
        if g i ≤ M then p i.1 (g i)
        else 1 - (range (M + 1)).sum (fun m => p i.1 m)
    Ω.sum (fun g => wt g * S.prod (fun m => if ∃ i : Fin K, g i = m then 1 + u m else 1)) ≤
      S.prod (fun m =>
        1 + u m * (1 - (range K).prod (fun k => 1 - p k m))) := by
 induction K generalizing u with
 | zero =>
  intro Ω wt; have hΩ : Ω={Fin.elim0}:= by
   ext g;simp only [Ω,ep,fw]
   exact ⟨fun _=>funext fun i=>i.elim0,fun _ i=>i.elim0⟩
  simp [hΩ,wt]
 | succ K ih =>
  intro Ω wt; have hp1 : ∀ m≤M,p K m≤1:= fun m hm =>
   (gS (fun r hr=>hp0 K (by omega) r (Nat.le_of_lt_succ (d8.mp hr)))
    (d8.mpr (by omega))).trans (hpsum K (by omega))
  set Ω' : Finset (Fin K → ℕ):=Fintype.piFinset fun _ : Fin K=>range (M+2)
  let wt' : (Fin K → ℕ) → ℝ:= fun g=>(univ : Finset (Fin K)).prod fun i =>
   if g i≤M then p i.1 (g i) else 1-(range (M+1)).sum (fun m=>p i.1 m)
  let wl:ℕ → ℝ:= fun a =>
   if a≤M then p K a else 1-(range (M+1)).sum (fun m=>p K m)
  have hwl_sum : (range (M+2)).sum wl=1:= by
   rw [fY,d5 rfl fun a ha =>
    (if_pos (Nat.le_of_lt_succ (d8.mp ha)) : wl a=p K a)]
   rw [if_neg (by omega)];ring
  have hsP : Ω.sum (fun g=>wt g * S.prod (fun m=> if ∃ i : Fin (K+1),g i=m then 1+u m else 1)) =
   Ω'.sum (fun g'=>wt' g'*(range (M+2)).sum (fun a=>wl a *
    S.prod (fun m=> if (∃ i : Fin K,g' i=m) ∨ a=m then 1+u m else 1))):= by
   rw [d5 rfl fun _ _=>ed _ _ _,← sum_product'];symm
   refine sum_bij (fun (ga : (Fin K → ℕ) × ℕ) _=>Fin.snoc ga.1 ga.2) ?_ ?_ ?_ ?_
   · rintro ⟨g',a⟩ h
     rcases mem_product.mp h with ⟨hg',ha⟩;rw [ep] at hg' ⊢
     exact Fin.lastCases (by simpa using ha) fun j=> by simpa using hg' j
   · rintro ⟨g1,a1⟩ _ ⟨g2,a2⟩ _ h
     exact Prod.ext (funext fun j=> by simpa using congr_fun h j.castSucc)
      (by simpa using congr_fun h (Fin.last K))
   · intro g hg
     rw [ep] at hg
     exact ⟨(Fin.init g,g (Fin.last K)),mem_product.mpr
      ⟨ep.mpr fun j=>hg j.castSucc,hg (Fin.last K)⟩,Fin.snoc_init_self g⟩
   · rintro ⟨g',a⟩ _
     have hwt : wt (Fin.snoc g' a)=wt' g'*wl a:= by
      simp only [wt,wt',wl,Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,
       Fin.val_castSucc,Fin.val_last]
     rw [hwt,ez];congr 2; refine fF rfl fun m _ => ?_
     have hiff : ((∃ i : Fin K,g' i=m) ∨ a=m) ↔
      ∃ i : Fin (K+1),Fin.snoc (α:= fun _ => ℕ) g' a i=m:= by
      constructor
      · rintro (⟨i,hi⟩ | ha)
        · exact ⟨i.castSucc,by simp [Fin.snoc_castSucc,hi]⟩
        · exact ⟨Fin.last K,by simp [Fin.snoc_last,ha]⟩
      · rintro ⟨i,hi⟩
        refine i.lastCases ?_ ?_ hi
        · rw [Fin.snoc_last];exact Or.inr
        · intro j;rw [Fin.snoc_castSucc];exact fun hj=>Or.inl ⟨j,hj⟩
     simp only [hiff]
  have hsT : ∀ T : Finset ℕ,T ⊆ S →
   (range (M+2)).sum (fun a=>wl a*T.prod (fun m=> if a=m then 1+u m else 1)) ≤
    T.prod (fun m=>1+p K m*u m):= fun T hTS=> by
   have hpt : ∀ a:ℕ,T.prod (fun m=> if a=m then 1+u m else 1) =
    1+T.sum (fun m=> if a=m then u m else 0):= fun a=> by
    by_cases haT : a∈T
    · rw [←mul_prod_erase T _ haT,if_pos rfl,
       prod_eq_one fun m hm=>if_neg (ne_of_mem_erase hm).symm,eO,
       ← fS T _ haT,if_pos rfl,
       fI fun m hm=>if_neg (ne_of_mem_erase hm).symm,e6]
    · rw [prod_eq_one fun m hm=>if_neg fun (h : a=m)=>haT (h ▸ hm),
       fI fun m hm=>if_neg fun (h : a=m)=>haT (h ▸ hm),e6]
   have hlhs : (range (M+2)).sum (fun a=>wl a*T.prod (fun m=> if a=m then 1+u m else 1)) =
    1+T.sum (fun m=>p K m*u m):= by
    simp_rw [hpt,gu,eO,el,hwl_sum,ed];rw [sum_comm];congr 1; refine d5 rfl fun m hm => ?_
    have hmM : m≤M:=hSM m (hTS hm)
    rw [←fS _ _ (d8.mpr (by omega) : m∈range (M+2)),if_pos rfl,
     fI fun a ha=> by rw [if_neg (ne_of_mem_erase ha),eJ],e6]
    simp only [wl,if_pos hmM]
   rw [hlhs];clear hlhs hpt
   induction T using Finset.induction_on with
   | empty=>simp
   | insert r T hr ihT =>
    have hrS : r∈S:=hTS (mem_insert_self r T);have hTS' : T ⊆ S:=(subset_insert r T).trans hTS
    have hpr : 0≤p K r*u r:=d7 (hp0 K (by omega) r (hSM r hrS)) (hu r hrS)
    have hsn : 0≤T.sum fun m=>p K m*u m:=es fun m hm =>
     d7 (hp0 K (by omega) m (hSM m (hTS' hm))) (hu m (hTS' hm))
    rw [sum_insert hr,prod_insert hr]
    exact (by linarith [d7 hpr hsn] : 1+(p K r*u r+T.sum fun m=>p K m*u m) ≤
     (1+p K r*u r)*(1+T.sum fun m=>p K m*u m)).trans
     (bW (ihT hTS') (by linarith))
  set u':ℕ → ℝ:= fun m=>(1-p K m)*u m/(1+p K m*u m); have hpu : ∀ m∈S,0≤p K m*u m:= fun m hm =>
   d7 (hp0 K (by omega) m (hSM m hm)) (hu m hm)
  have hu' : ∀ m∈S,0≤u' m:= fun m hm =>
   fh (d7 (by linarith [hp1 m (hSM m hm)]) (hu m hm)) (by linarith [hpu m hm])
  have hcD : ∀ g' : Fin K → ℕ,(range (M+2)).sum (fun a=>wl a *
   S.prod (fun m=> if (∃ i : Fin K,g' i=m) ∨ a=m then 1+u m else 1)) ≤
   S.prod (fun m=>1+p K m*u m) *
    S.prod (fun m=> if ∃ i : Fin K,g' i=m then 1+u' m else 1):= fun g'=> by
   classical
   set S1:=S.filter fun m => ∃ i : Fin K,g' i=m; set S0:=S.filter fun m => ¬∃ i : Fin K,g' i=m
   have hpA : ∀ f:ℕ → ℝ,S.prod f=S1.prod f*S0.prod f:= fun f =>
    (prod_filter_mul_prod_filter_not S (fun m => ∃ i : Fin K,g' i=m) f).symm
   have hl : (range (M+2)).sum (fun a=>wl a *
    S.prod (fun m=> if (∃ i : Fin K,g' i=m) ∨ a=m then 1+u m else 1)) =
    S1.prod (fun m=>1+u m)*(range (M+2)).sum (fun a=>wl a *
     S0.prod (fun m=> if a=m then 1+u m else 1)):= by
    rw [ed]; refine d5 rfl fun a _ => ?_
    have e1 : S1.prod (fun m=> if (∃ i : Fin K,g' i=m) ∨ a=m then 1+u m else 1) =
     S1.prod (fun m=>1+u m) :=
     fF rfl fun m hm=>if_pos (Or.inl (dZ.mp hm).2)
    have e0 : S0.prod (fun m=> if (∃ i : Fin K,g' i=m) ∨ a=m then 1+u m else 1) =
     S0.prod (fun m=> if a=m then 1+u m else 1):=fF rfl fun m hm=> by
     have h0:=(dZ.mp hm).2;by_cases ham : a=m
     · rw [if_pos (Or.inr ham),if_pos ham]
     · rw [if_neg (by rintro (h | h);exacts [h0 h,ham h]),if_neg ham]
    rw [hpA,e1,e0];ring
   rw [hl]
   refine (bW (hsT S0 (filter_subset _ S))
    (gf fun m hm=> by linarith [hu m (mem_of_mem_filter m hm)])).trans_eq ?_
   rw [←fX,hpA (fun m =>
    (1+p K m*u m)*if ∃ i : Fin K,g' i=m then 1+u' m else 1)]
   congr 1
   · refine fF rfl fun m hm => ?_
     rcases dZ.mp hm with ⟨hmS,hex⟩; have h1 : 1+p K m*u m≠0:= by linarith [hpu m hmS]
     rw [if_pos hex];dsimp only [u'];rw [gu,eO,mul_div_cancel₀ _ h1];ring
   · exact fF rfl fun m hm=> by rw [if_neg (dZ.mp hm).2,eO]
  have hwt' : ∀ g' : Fin K → ℕ,0≤wt' g':= fun g'=>gf fun i _=> by
   split_ifs with h
   · exact hp0 i.1 (by omega) (g' i) h
   · linarith [hpsum i.1 (by omega)]
  rw [hsP]
  calc Ω'.sum (fun g'=>wt' g'*_)
        ≤ S.prod (fun m=>1+p K m*u m)*Ω'.sum (fun g'=>wt' g' *
         S.prod (fun m=> if ∃ i : Fin K,g' i=m then 1+u' m else 1)):= by
         rw [ed]; exact ee fun g' _ =>
          (bW (hcD g') (hwt' g')).trans_eq (by ring)
   _ ≤ S.prod (fun m=>1+p K m*u m)*S.prod (fun m =>
    1+u' m*(1-(range K).prod fun k=>1-p k m)) :=
    bW (ih (fun k hk=>hp0 k (by omega)) (fun k hk=>hpsum k (by omega)) u' hu')
     (gf fun m hm=> by linarith [hpu m hm])
   _ = S.prod (fun m=>1+u m*(1-(range (K+1)).prod fun k=>1-p k m)):= by
    rw [←fX]; refine fF rfl fun m hm => ?_
    have : 1+p K m*u m≠0:= by linarith [hpu m hm]
    rw [prod_range_succ];dsimp only [u'];field_simp;ring
private lemma cE {K : ℕ} (a b : Fin K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, a i + b i ≤ 1) :
    (Finset.univ : Finset (Fin K)).prod (fun i => 1 - a i - b i) ≤
      ((Finset.univ : Finset (Fin K)).prod (fun i => 1 - a i)) *
        ((Finset.univ : Finset (Fin K)).prod (fun i => 1 - b i)) := by
 rw [←fX]
 exact pLP (fun i _=> by linarith [hab i]) fun i _=> by
  linarith [d7 (ha i) (hb i)]
private lemma cF {c0 a b θ : ℝ} (hc0 : 0 < c0)
  (ha : c0 ≤ a) (hb : c0 ≤ b) (hab : a + b ≤ 1) (k : ℕ) :
  (1 - (a + b)) + ‖(a : ℂ) + (b : ℂ) * Complex.exp (Complex.I * ((k : ℝ) * θ : ℂ))‖ ≤
  exp (-(c0 ^ 2 * (1 - cos ((k : ℝ) * θ)))) := by
 set s:=a+b;set t:=1-cos ((k:ℝ)*θ);set z:ℂ:=(a:ℂ)+(b:ℂ)*Complex.exp (Complex.I*((k:ℝ)*θ:ℂ))
 have ht0 : 0≤t:= by linarith [cos_le_one ((k:ℝ)*θ)]
 have hs0 : 0<s:= by linarith
 have hnsq : ‖z‖ ^ 2=s^2-2*a*b*t:= by
  have hre : z.re=a+b*cos ((k:ℝ)*θ):= by
   dsimp only [z];rw [e9 Complex.I,← Complex.ofReal_mul,Complex.exp_mul_I]
   simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.cos_ofReal_re,Complex.sin_ofReal_re,Complex.sin_ofReal_im,Complex.I_re,
    Complex.I_im];ring
  have him : z.im=b*sin ((k:ℝ)*θ):= by
   dsimp only [z];rw [e9 Complex.I,← Complex.ofReal_mul,Complex.exp_mul_I]
   simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.cos_ofReal_im,Complex.sin_ofReal_re,Complex.sin_ofReal_im,Complex.I_re,
    Complex.I_im];ring
  rw [Complex.sq_norm,Complex.normSq_apply,hre,him]
  dsimp only [s,t];linear_combination b^2*sin_sq_add_cos_sq ((k:ℝ)*θ)
 have hrnn : 0≤s-a*b/s*t:= by
  rw [eE,div_mul_eq_mul_div,fd hs0]; have hab0 : 0≤a*b:=d7 (hc0.le.trans ha) (hc0.le.trans hb)
  linarith [bW (show t≤2 by linarith [neg_one_le_cos ((k:ℝ)*θ)]) hab0,ew (a-b)]
 have hnle : ‖z‖ ≤ s-a*b/s*t:= by
  rw [←gY (norm_nonneg z),← gY hrnn]
  exact fZ (by
   rw [hnsq,show (s-a*b/s*t)^2=s^2-2*a*b*t+(a*b/s*t)^2 by
    field_simp;ring]
   linarith [ew (a*b/s*t)])
 have hab_lb : c0^2≤a*b:= by rw [sq];exact em ha hb hc0.le (hc0.le.trans ha)
 have hc2 : c0^2≤a*b/s:=hab_lb.trans
  ((eH hs0).mpr (b4 (dY (by positivity) hab_lb) hab))
 linarith [bX hc2 ht0,eg (-(c0^2*t))]
private lemma cG (A B : ℕ) {θ : ℝ}
  (hθ0 : 0 < |θ|) (hπ : |θ| ≤ π) :
  |(Icc A B).sum (fun k => cos ((k : ℝ) * θ))| ≤ 1 / |sin (θ / 2)| := by
 have hsne : 0 < |sin (θ/2)| := by
  have hh : 0 < |θ| / 2 ∧ |θ| / 2<π:=⟨by linarith,by linarith [f0]⟩
  rcases le_total 0 θ with h | h
  · rw [d6 h] at hh
    exact abs_pos.mpr (sin_pos_of_pos_of_lt_pi hh.1 hh.2).ne'
  · rw [gC h] at hh;rw [←gy,← sin_neg]
    exact abs_pos.mpr (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
 by_cases hAB : A≤B
 · have hgen : ∀ t:ℕ,(Icc A (A+t)).sum (fun k=>2*sin (θ/2)*cos ((k:ℝ)*θ)) =
    sin ((((A+t:ℕ):ℝ)+1/2)*θ)-sin (((A:ℝ)-1/2)*θ):= fun t=> by
    induction t with
    | zero =>
     simp only [Nat.add_zero,Icc_self,sum_singleton]
     rw [show ((A:ℝ)+1/2)*θ=(A:ℝ)*θ+θ/2 by ring,
      show ((A:ℝ)-1/2)*θ=(A:ℝ)*θ-θ/2 by ring,sin_add,sin_sub];ring
    | succ r ih =>
     rw [show A+(r+1)=A+r+1 by omega,sum_Icc_succ_top (by omega),ih,
      show (((A+r+1:ℕ):ℝ)+1/2)*θ=((A+r+1:ℕ):ℝ)*θ+θ/2 by ring,
      show (((A+r:ℕ):ℝ)+1/2)*θ=((A+r+1:ℕ):ℝ)*θ-θ/2 by
       push_cast;ring,sin_add,sin_sub];ring
   have htE:=hgen (B-A);rw [show A+(B-A)=B by omega,← ed] at htE;have ha:=congrArg abs htE
   rw [fs,fs,eR eV] at ha;rw [eH hsne,e9]
   linarith [abs_sub (sin (((B:ℝ)+1/2)*θ)) (sin (((A:ℝ)-1/2)*θ)),
    abs_sin_le_one (((B:ℝ)+1/2)*θ),abs_sin_le_one (((A:ℝ)-1/2)*θ)]
 · rw [Icc_eq_empty hAB,sum_empty,abs_zero];positivity
private lemma cH {u : ℝ} (hu : |u| ≤ π / 2) :
  2 / π * |u| ≤ |sin u| := by
 rcases le_total 0 u with h | h
 · rw [d6 h] at hu ⊢
   linarith [mul_le_sin h hu,le_abs_self (sin u)]
 · have hn : 0 ≤ -u:=neg_nonneg.mpr h
   rw [←gy u,d6 hn] at hu ⊢;rw [←gy (sin u),← sin_neg]
   linarith [mul_le_sin hn hu,le_abs_self (sin (-u))]
private lemma cI {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ cos t := by
 have hm : MonotoneOn (fun s=>cos s-(1-s^2/2)) (Set.Ici 0) :=
  eC (gB 0) (by fun_prop)
   (fun _ _=>(by fun_prop : DifferentiableAt ℝ _ _).differentiableWithinAt) fun s hs=> by
    rw [gO] at hs; have hd : HasDerivAt (fun w=>cos w-(1-w^2/2)) (s-sin s) s :=
     ((hasDerivAt_cos s).sub (((eX 2 s).div_const 2).const_sub 1)).congr_deriv (by ring)
    rw [hd.deriv];linarith [sin_le hs.le]
 have h0:=hm (eS.mpr le_rfl) ht ht;norm_num at h0;linarith
private lemma cK {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ sin t := by
 have hm : MonotoneOn (fun s=>sin s-(s-s^3/6)) (Set.Ici 0) :=
  eC (gB 0) (by fun_prop)
   (fun _ _=>(by fun_prop : DifferentiableAt ℝ _ _).differentiableWithinAt) fun s hs=> by
    rw [gO] at hs
    have hd : HasDerivAt (fun w=>sin w-(w-w^3/6)) (cos s-(1-s^2/2)) s := ((hasDerivAt_sin s).sub
     ((et s).sub ((eX 3 s).div_const 6))).congr_deriv (by ring)
    rw [hd.deriv];linarith [cI hs.le]
 have h0:=hm (eS.mpr le_rfl) ht ht;norm_num at h0;linarith
private lemma cL : π < 13 / 4 := by
 have hs:=cK (gG f0 (by norm_num : (0:ℝ)<6)).le;rw [sin_pi_div_six] at hs
 have h1 : π/6≤3/5:= by
  linarith [b5 (by positivity : 0≤π/6) (by linarith [pi_le_four] : π/6≤2/3) 3]
 linarith [b5 (by positivity : 0≤π/6) h1 3]
private lemma cM {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 / 3 ≤ 1 - cos x := by
 set t := |x| / 2
 have ht0 : 0≤t:= by positivity
 have ht1 : t≤1/2:= by dsimp only [t];linarith
 have ht2 : t^2≤1/4:=(b5 ht0 ht1 2).trans_eq (by norm_num)
 have hst : (5/6)*t≤sin t:= by
  linarith [cK ht0,show t^3≤t/4 by
   rw [show t^3=t*t^2 by ring];linarith [bW ht2 ht0]]
 have hst2 : (25/36)*t^2≤sin t^2 := (show (25/36)*t^2=((5/6)*t)^2 by ring).trans_le
  (b5 (by positivity) hst 2)
 rw [←cos_abs,← sq_abs x,show |x| = 2*t by dsimp only [t];ring,cos_two_mul]
 linarith [sin_sq_add_cos_sq t,ew t]
private lemma cN {K : ℕ} (hK : 1 ≤ K)
  (B : Finset ℕ) (hBS : B ⊆ Icc (2 * K) (20 * K))
  (hdense : (Icc (2 * K) (20 * K) \ B).card ≤ K) {θ : ℝ} (hθ : |θ| ≤ π) :
  if |θ| ≤ 1 / (4 * (K : ℝ)) then (K : ℝ) ^ 3 * θ ^ 2 ≤ B.sum (fun k => 1 - cos ((k : ℝ) * θ))
  else 3 * (K : ℝ) ≤ B.sum (fun k => 1 - cos ((k : ℝ) * θ)) := by
 have hnn : ∀ k:ℕ,0≤1-cos ((k:ℝ)*θ):= fun k=> by linarith [cos_le_one ((k:ℝ)*θ)]
 split_ifs with hsm
 · set S':=Icc (2*K) (4*K)
   have hsub : S' ⊆ Icc (2*K) (20*K):= fun k hk =>
    d2.mpr ⟨(d2.mp hk).1,(d2.mp hk).2.trans (by omega)⟩
   have hdl:=(card_le_card (sdiff_subset_sdiff hsub Subset.rfl)).trans hdense
   have hci : K≤(S' ∩ B).card:= by
    have h1:=card_sdiff_add_card_inter S' B
    have h2 : S'.card=2*K+1:= by simp [S',Nat.card_Icc];omega
    omega
   have hpt : ∀ k∈S' ∩ B,(K:ℝ)^2*θ^2≤1-cos ((k:ℝ)*θ):= fun k hk=> by
    have hkS:=d2.mp (mem_inter.mp hk).1; have hkθ : |(k:ℝ)*θ| ≤ 1:= by
     rw [fs,d6 (ef k)]
     exact (em (by exact_mod_cast hkS.2 : (k:ℝ)≤4*K) hsm
      (fu θ) (by positivity)).trans_eq (mul_one_div_cancel (by positivity))
    have h4 : 4*(K:ℝ)^2*θ^2≤((k:ℝ)*θ)^2:= by
     rw [f3,show 4*(K:ℝ)^2=(2*(K:ℝ))^2 by ring]
     exact bX (b5 (by positivity) (by exact_mod_cast hkS.1) 2) (ew θ)
    linarith [cM hkθ,show 0≤(K:ℝ)^2*θ^2 by positivity]
   refine ((show (K:ℝ)^3*θ^2=(K:ℝ)*((K:ℝ)^2*θ^2) by ring).trans_le
    (bX (eA.mpr hci) (by positivity))).trans ?_
   rw [←fi,← fH]; exact (ee hpt).trans (eT inter_subset_right fun k _ _=>hnn k)
 · have hθgt : 1/(4*(K:ℝ)) < |θ| := lt_of_not_ge hsm
   set S:=Icc (2*K) (20*K)
   have hsp : S.sum (fun k=>1-cos ((k:ℝ)*θ)) = (S \ B).sum (fun k=>1-cos ((k:ℝ)*θ)) +
    B.sum (fun k=>1-cos ((k:ℝ)*θ)):= by
    rw [←sum_union sdiff_disjoint,sdiff_union_of_subset hBS]
   have hmiss : (S \ B).sum (fun k=>1-cos ((k:ℝ)*θ))≤2*(K:ℝ) :=
    ((sum_le_sum (s:=S \ B) fun k _=>(by linarith [neg_one_le_cos ((k:ℝ)*θ)] :
     1-cos ((k:ℝ)*θ)≤2)).trans_eq (by simp [sum_const];ring)).trans
     (bW (eA.mpr hdense) eV.le)
   have hslb : 1/(4*π*(K:ℝ)) ≤ |sin (θ/2)| := by
    have h2p : (0:ℝ)<2:=eV;have h1:=cH (u:=θ/2) (by rw [abs_div,eR h2p];linarith)
    rw [abs_div,eR h2p,show 2/π*(|θ| / 2)=1/π * |θ| by ring] at h1
    exact ((show 1/(4*π*(K:ℝ))=1/π*(1/(4*(K:ℝ))) by
     field_simp).trans_le (bW hθgt.le (by positivity))).trans h1
   have hcub : S.sum (fun k=>cos ((k:ℝ)*θ))≤4*π*(K:ℝ) :=
    (le_abs_self _).trans ((cG (2*K) (20*K) (lt_trans (by positivity) hθgt) hθ).trans
     ((bY (by positivity) hslb).trans_eq (one_div_one_div _)))
   have hSc : S.card=18*K+1:= by simp [S,Nat.card_Icc];omega
   have hSlb : 5*(K:ℝ)≤S.sum (fun k=>1-cos ((k:ℝ)*θ)):= by
    rw [eu,fH,hSc,fi,eO];push_cast; linarith [bX (by linarith [cL] : 4*π≤13) (ef K)]
   linarith
private lemma cO (x : ℝ) :
  ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
 rw [←sq_le_sq₀ (norm_nonneg _) (fu x),sq_abs,← Complex.normSq_eq_norm_sq,
  Complex.exp_mul_I,Complex.normSq_apply]
 simp only [Complex.sub_re,Complex.add_re,Complex.cos_ofReal_re,Complex.mul_re,
  Complex.sin_ofReal_re,Complex.I_re,eJ,Complex.sin_ofReal_im,Complex.I_im,eO,
  sub_self,e6,Complex.one_re,Complex.sub_im,Complex.add_im,Complex.cos_ofReal_im,
  Complex.mul_im,gH,Complex.one_im,sub_zero]
 have hcs:=cos_sq_add_sin_sq x;have hc:=cI (fu x);rw [cos_abs,sq_abs] at hc
 linarith [show (cos x-1)*(cos x-1)+sin x*sin x = (cos x^2+sin x^2)+1-2*cos x by ring]
private lemma cP {K : ℕ} (hK : 1 ≤ K) {c0 : ℝ} (hc0 : 0 < c0)
    (B : Finset ℕ) (hBS : B ⊆ Icc (2 * K) (20 * K))
    (hdense : (Icc (2 * K) (20 * K) \ B).card ≤ K)
    (α : ℕ → ℝ) (hα_lo : ∀ k ∈ B, c0 ≤ α k) (hα_hi : ∀ k ∈ B, c0 ≤ 1 - α k) :
    let ΩB : Finset (B → ℕ) := Fintype.piFinset (fun _ : B => range 2)
    let pB : (B → ℕ) → ℝ := fun η =>
      (Finset.univ : Finset B).prod fun k => if η k = 1 then α k.1 else 1 - α k.1
    let sumB : (B → ℕ) → ℤ := fun η =>
      (Finset.univ : Finset B).sum fun k => ((k.1 * η k : ℕ) : ℤ)
    (∀ a : ℤ, ΩB.sum (fun η => if sumB η = a then pB η else 0) ≤
      (12 / c0 ^ 6) * ((K : ℝ) ^ (3 : ℕ)) ^ (-(1 / 2 : ℝ))) ∧
    (∀ a b : ℤ, |ΩB.sum (fun η => if sumB η = a then pB η else 0) -
        ΩB.sum (fun η => if sumB η = b then pB η else 0)| ≤
      (12 / c0 ^ 6) * |(a : ℝ) - (b : ℝ)| / (K : ℝ) ^ 3) := by
 intro WB pB sB;have hP : 0<π:=f0
 set ψ:ℝ → ℂ:= fun θ=>B.prod fun k =>
  ((1-α k:ℝ):ℂ)+(α k:ℂ)*Complex.exp (Complex.I*((k:ℝ)*θ:ℂ))
 let pmf:ℤ → ℝ:= fun a=>WB.sum fun η=> if sB η=a then pB η else 0
 have hF4 : ∀ a:ℤ,(pmf a:ℂ) = ((1/(2*π):ℝ):ℂ) * ∫ θ in (-π)..π,
  Complex.exp (-(Complex.I*((a:ℝ)*θ:ℂ)))*ψ θ:= fun a=> by
  have hexp : ∀ θ:ℝ,Complex.exp (-(Complex.I*((a:ℝ)*θ:ℂ)))*ψ θ = WB.sum fun η=>(pB η:ℂ) *
   Complex.exp (Complex.I*((((sB η-a:ℤ):ℝ)*θ:ℂ))):= fun θ=> by
   have hψ : ψ θ=WB.sum fun η =>
    (pB η:ℂ)*Complex.exp (Complex.I*((sB η:ℝ)*θ:ℂ)):= by
    dsimp only [ψ,pB,sB,WB]
    rw [←prod_coe_sort B,fF rfl fun (k : B) _=>(by simp [sum_range_succ] :
     ((1-α k.1:ℝ):ℂ)+(α k.1:ℂ)*Complex.exp (Complex.I*((k.1:ℝ)*θ:ℂ)) =
      (range 2).sum fun v=>((if v=1 then α k.1 else 1-α k.1:ℝ):ℂ) *
       Complex.exp (Complex.I*(((k.1*v:ℕ):ℝ)*θ:ℂ))),prod_univ_sum]
    refine d5 rfl fun η _ => ?_
    rw [fX,Complex.ofReal_prod,← Complex.exp_sum]; congr 1;push_cast;rw [←ed,← gr]
   rw [hψ,ed]; refine d5 rfl fun _ _ => ?_
   rw [mul_left_comm,← Complex.exp_add];congr 2;push_cast;ring
  have horth : ∀ m:ℤ,(∫ θ in (-π)..π,Complex.exp (Complex.I*((m:ℝ)*θ:ℂ))) =
   if m=0 then (2*π:ℂ) else 0:= fun m=> by
   by_cases hm : m=0
   · subst hm;simp [integral_const,show π - -π=2*π by ring]
   · have hne : Complex.I*(m:ℂ)≠0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
     have hF : ∀ θ∈Set.uIcc (-π) π,HasDerivAt
      (fun t:ℝ=>Complex.exp (Complex.I*((m:ℝ)*t:ℂ))/(Complex.I*(m:ℂ)))
      (Complex.exp (Complex.I*((m:ℝ)*θ:ℂ))) θ:= fun θ _=> by
      have h2 : HasDerivAt (fun t:ℝ=>Complex.I*((m:ℝ)*t:ℂ)) (Complex.I*(m:ℂ)) θ :=
       ((((Complex.ofRealCLM.hasDerivAt (x:=θ)).const_mul (m:ℂ)).const_mul
        Complex.I).congr_of_eventuallyEq (ff fun _=> by simp)).congr_deriv
        (by simp)
      exact (h2.cexp.div_const _).congr_deriv (mul_div_cancel_right₀ _ hne)
     have hper : Complex.exp (Complex.I*((m:ℝ)*(π:ℂ))) =
      Complex.exp (Complex.I*((m:ℝ)*((-π:ℝ):ℂ))) :=
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨m,by push_cast;ring⟩
     rw [if_neg hm,gi hF (bV (by fun_prop) _ _),hper,sub_self]
  simp_rw [hexp]
  rw [integral_finsetSum fun _ _=>(by fun_prop : Continuous _).intervalIntegrable _ _,
   ed];simp only [pmf,Complex.ofReal_sum]
  refine d5 rfl fun η _ => ?_
  rw [fW,horth (sB η-a)];by_cases he : sB η=a
  · rw [if_pos he,if_pos (sub_eq_zero.mpr he)]
    have : (π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hP.ne';push_cast;field_simp
  · rw [if_neg he,if_neg (sub_ne_zero.mpr he)];simp
 set A:ℝ:=c0^2*(K:ℝ)^3
 have hAp : 0<A:= by positivity
 have hψu : ∀ θ:ℝ,|θ| ≤ π → ‖ψ θ‖ ≤ if |θ| ≤ 1/(4*(K:ℝ)) then exp (-(A*θ^2))
  else exp (-(3*c0^2*(K:ℝ))):= fun θ hθ=> by
  have hpr : ‖ψ θ‖ ≤ exp (-(c0^2*B.sum fun k=>1-cos ((k:ℝ)*θ))):= by
   simp only [ψ,norm_prod,ed,← sum_neg_distrib,exp_sum]
   refine pLP (fun _ _=>norm_nonneg _) fun k hk => ?_
   simpa [sub_add_cancel] using cF hc0 (hα_hi k hk) (hα_lo k hk) (by linarith) k (θ:=θ)
  have hlb:=cN hK B hBS hdense hθ;refine hpr.trans ?_
  split_ifs at hlb ⊢ <;> exact ei.mpr (by linarith [bW hlb (ew c0)])
 have hc01 : c0≤1:= by
  have h1:=card_sdiff_add_card_inter (Icc (2*K) (20*K)) B
  have h2 : (Icc (2*K) (20*K)).card=18*K+1:= by simp [Nat.card_Icc];omega
  rw [inter_eq_right.mpr hBS,h2] at h1;rcases card_pos.mp (by omega : 0<B.card) with ⟨k,hk⟩
  linarith [hα_lo k hk,hα_hi k hk]
 have htc : exp (-(3*c0^2*(K:ℝ)))≤1/(c0^6*(K:ℝ)^3):= by
  set x:=c0^2*(K:ℝ); have hxp : 0<x:= by positivity
  have hs:=sum_le_exp_of_nonneg (by positivity : 0≤3*x) 4
  norm_num [fY,Nat.factorial] at hs
  rw [show (3*x)^3=27*x^3 by ring] at hs
  rw [show 3*c0^2*(K:ℝ)=3*x by dsimp only [x];ring,gx,fg,
   show c0^6*(K:ℝ)^3=x^3 by dsimp only [x];ring]
  exact bY (by positivity) (by linarith [ew x,fU hxp 3])
 refine ⟨fun a => ?_,fun a b => ?_⟩
 · have hnn : 0≤WB.sum fun η=> if sB η=a then pB η else 0:=es fun η _=> by
    split_ifs
    · exact gf fun k _=> by split_ifs <;> linarith [hα_lo k.1 k.2,hα_hi k.1 k.2]
    · exact le_rfl
   have hnm : pmf a ≤ (1/(2*π)) * ∫ θ in (-π)..π,‖ψ θ‖ := by
    have h1:=congrArg norm (hF4 a);have hnn' : 0≤pmf a:=hnn
    rw [fR,ey hnn',gR,fR, ey (by positivity)] at h1
    rw [h1]; refine bW ((gI (by linarith)).trans_eq (gK fun θ _ => ?_)) (by positivity)
    rw [gR,show -(Complex.I*((a:ℝ)*θ:ℂ)) = ((-(a:ℝ)*θ:ℝ):ℂ)*Complex.I by push_cast;ring, fz,eY]
   have hci : IntervalIntegrable (fun θ=>1/(1+A*θ^2)) MeasureTheory.volume (-π) π :=
    (continuous_const.div (by fun_prop) fun θ=> by positivity).intervalIntegrable _ _
   have hF : ∀ θ∈Set.uIcc (-π) π,HasDerivAt
    (fun t:ℝ=>arctan (√A*t)/√A) (1/(1+A*θ^2)) θ:= fun θ _=> by
    refine ((((et θ).const_mul (√A)).arctan).div_const (√A)).congr_deriv ?_
    have : √A≠0:=(fy.mpr hAp).ne';field_simp;rw [fT hAp.le];rfl
   have haN : (∫ θ in (-π)..π,1/(1+A*θ^2))≤π/√A:= by
    have ha1:=arctan_lt_pi_div_two (√A*π);have ha2:=neg_pi_div_two_lt_arctan (√A * -π)
    rw [gi hF hci,← sub_div];exact b3 (by linarith) (gM A)
   have hiN : (∫ θ in (-π)..π,‖ψ θ‖) ≤ π/√A+2*π*exp (-(3*c0^2*(K:ℝ))):= by
    have hci2 : IntervalIntegrable (fun θ:ℝ=>1/(1+A*θ^2) +
     exp (-(3*c0^2*(K:ℝ)))) MeasureTheory.volume (-π) π :=
     hci.add eQ
    refine (fk (by linarith) (bV (by fun_prop) _ _) hci2 fun θ hθ => ?_).trans ?_
    · have hu:=hψu θ (gj.mpr hθ)
      split_ifs at hu
      · have he : exp (-(A*θ^2))≤1/(1+A*θ^2):= by
         rw [gx,fg]; exact bY (by positivity) (by linarith [eg (A*θ^2)])
        linarith [d3 (-(3*c0^2*(K:ℝ)))]
      · linarith [show 0≤1/(1+A*θ^2) by positivity]
    · rw [integral_add hci eQ,integral_const,fb];linarith
   have hC6 : c0^6≤c0:= by simpa using eh hc0.le hc01 (by omega : 1≤6)
   have hK3 : 0<(K:ℝ)^3:=fU (ec.mpr hK) 3; have hKs : √((K:ℝ)^3)≤(K:ℝ)^3:= by
    have h1K : (1:ℝ)≤(K:ℝ)^3:=one_le_pow₀ (Nat.one_le_cast.mpr hK)
    exact (fZ (by rw [sq];exact fa hK3.le h1K)).trans_eq (gY hK3.le)
   have ht1 : 1/(2*√A)≤(1/c0^6)/√((K:ℝ)^3):= by
    simp only [A,gQ (ew c0),gY hc0.le];rw [div_div]
    have h1:=bX hC6 (gM ((K:ℝ)^3));have h2:=fr hc0 (fy.mpr hK3)
    exact bY (by positivity) (by linarith)
   have ht2 : exp (-(3*c0^2*(K:ℝ)))≤(1/c0^6)/√((K:ℝ)^3):= by
    refine htc.trans ?_;rw [←div_div];exact bZ (by positivity) (fy.mpr hK3) hKs
   rw [gd (by positivity),fg,← fN]
   refine (hnm.trans (bW hiN (by positivity))).trans ?_
   rw [show 1/(2*π)*(π/√A + 2*π*exp (-(3*c0^2*(K:ℝ)))) =
    1/(2*√A)+exp (-(3*c0^2*(K:ℝ))) by field_simp,
    show 12/c0^6*(1/√((K:ℝ)^3)) = 12*((1/c0^6)/√((K:ℝ)^3)) by ring]
   linarith [show 0<(1/c0^6)/√((K:ℝ)^3) by positivity]
 · have hdf : |pmf a-pmf b| ≤ (|(a:ℝ)-(b:ℝ)| / (2*π)) * ∫ θ in (-π)..π,|θ| * ‖ψ θ‖ := by
    have h1:=congrArg norm (congrArg₂ (· - ·) (hF4 a) (hF4 b))
    rw [←Complex.ofReal_sub,fR,fl,← go,gR, fR,ey (by positivity),
     ← f4 (bV (by fun_prop) _ _) (bV (by fun_prop) _ _)] at h1
    rw [h1]; have hpt : ∀ θ:ℝ,‖Complex.exp (-(Complex.I*((a:ℝ)*θ:ℂ)))*ψ θ -
     Complex.exp (-(Complex.I*((b:ℝ)*θ:ℂ)))*ψ θ‖ ≤
     |(a:ℝ)-(b:ℝ)| * (|θ| * ‖ψ θ‖):= fun θ=> by
     rw [←sub_mul,gR,← ez |(a:ℝ)-(b:ℝ)|];refine bX ?_ (norm_nonneg _)
     rw [show Complex.exp (-(Complex.I*((a:ℝ)*θ:ℂ))) - Complex.exp (-(Complex.I*((b:ℝ)*θ:ℂ))) =
      Complex.exp (((-(b:ℝ)*θ:ℝ):ℂ)*Complex.I) *
       (Complex.exp (((((b:ℝ)-(a:ℝ))*θ:ℝ):ℂ)*Complex.I)-1) by
      rw [go,eO,← Complex.exp_add]
      exact congrArg₂ (· - ·) (congrArg Complex.exp (by push_cast;ring))
       (congrArg Complex.exp (by push_cast;ring)),
      gR,fz,eY]
     exact (cO _).trans_eq (by rw [fs,f7])
    have hin:=(gI (by linarith)).trans
     (integral_mono_on (a := -π) (b:=π) (μ:=MeasureTheory.volume) (by linarith)
      (bV (by fun_prop) _ _)
      (bV (by fun_prop) _ _) fun θ _=>hpt θ)
    rw [fW] at hin; exact (bW (a:=1/(2*π)) hin (by positivity)).trans_eq (by ring)
   have hg1 : (∫ θ in (-π)..π,|θ| * exp (-(A*θ^2)))≤1/A:= by
    have hs:=integral_comp_neg (fun θ : ℝ => |θ| * exp (-(A*θ^2))) (a:=0) (b:=π)
    simp only [neg_zero,gy,neg_sq] at hs
    have hev : (∫ θ in (-π)..π,|θ| * exp (-(A*θ^2))) = 2 * ∫ θ in (0:ℝ)..π,θ*exp (-(A*θ^2)):= by
     have hci' : ∀ u v,IntervalIntegrable (fun θ => |θ| * exp (-(A*θ^2)))
      MeasureTheory.volume u v:=(by fun_prop : Continuous _).intervalIntegrable
     rw [←er (hci' (-π) 0) (hci' 0 π),← hs,← two_mul]
     refine congrArg (2 * ·) (gK fun θ hθ => ?_)
     rw [ev hP.le] at hθ;exact congrArg (· * _) (d6 hθ.1)
    have hF : ∀ θ∈Set.uIcc (0:ℝ) π,HasDerivAt (fun t => -(1/(2*A))*exp (-(A*t^2)))
     (θ*exp (-(A*θ^2))) θ:= fun θ _ =>
     ((((eX 2 θ).const_mul A).neg.exp).const_mul (-(1/(2*A)))).congr_deriv
      (by have:=hAp.ne';field_simp;simp only [Pi.neg_apply];ring)
    rw [hev,gi hF (bV (by fun_prop) _ _)]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,eJ,neg_zero, fm,eO]
    linarith [show 0≤1/(2*A)*exp (-(A*π^2)) by positivity,show 2*(1/(2*A))=1/A by field_simp]
   have hiθ : (∫ θ in (-π)..π,|θ| * ‖ψ θ‖) ≤ 1/A+2*π^2*exp (-(3*c0^2*(K:ℝ))):= by
    refine (fk (by linarith) (bV (by fun_prop) _ _)
     (bV (by fun_prop) _ _) (g:= fun θ =>
      |θ| * exp (-(A*θ^2))+π*exp (-(3*c0^2*(K:ℝ))))
     fun θ hθ => ?_).trans ?_
    · have hab:=gj.mpr hθ
      have hu:=hψu θ hab;split_ifs at hu
      · linarith [bW hu (fu θ),show 0≤π*exp (-(3*c0^2*(K:ℝ))) by positivity]
      · linarith [em hab hu (norm_nonneg _) hP.le,
         show 0 ≤ |θ| * exp (-(A*θ^2)) by positivity]
    · rw [integral_add (bV (by fun_prop) _ _) eQ,integral_const,fb]
      linarith
   have h1A : 1/(2*π*A)≤1/(c0^6*(K:ℝ)^3) := bY (by positivity) ((bX
    (eh hc0.le hc01 (by omega : 2≤6)) (by positivity)).trans
    (fa hAp.le (by linarith [b7])))
   have h2A : π*exp (-(3*c0^2*(K:ℝ)))≤4*(1/(c0^6*(K:ℝ)^3)) :=
    em (by linarith [cL]) htc (d3 _).le (by norm_num)
   refine (hdf.trans (bW hiθ (by positivity))).trans ?_
   rw [show |(a:ℝ)-(b:ℝ)| / (2*π) * (1/A+2*π^2*exp (-(3*c0^2*(K:ℝ)))) =
    |(a:ℝ)-(b:ℝ)| * (1/(2*π*A) + π*exp (-(3*c0^2*(K:ℝ)))) by field_simp,
    show 12/c0^6 * |(a:ℝ)-(b:ℝ)| / (K:ℝ)^3 =
     |(a:ℝ)-(b:ℝ)| * (12*(1/(c0^6*(K:ℝ)^3))) by field_simp]
   exact bW (by linarith [show 0<1/(c0^6*(K:ℝ)^3) by positivity]) (fu _)
private lemma cQ (m : ℕ) :
  (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ m) =
  2 * (2 ^ m * (m.factorial : ℝ)) ^ 2 / ((2 * m + 1).factorial : ℝ) := by
 induction m with
 | zero=>norm_num [integral_const]
 | succ k ih =>
  have hF : ∀ t∈Set.uIcc (-1:ℝ) 1,HasDerivAt (fun s:ℝ=>s*(1-s^2)^(k+1))
   (((2*k+3:ℕ):ℝ)*(1-t^2)^(k+1) - ((2*k+2:ℕ):ℝ)*(1-t^2)^k) t:= fun t _=> by
   refine ((et t).mul (((eX 2 t).const_sub 1).pow (k+1))).congr_deriv ?_
   simp only [id,Pi.pow_apply,fL,pow_succ (1-t^2) k];push_cast;ring
  have hiN:=gi hF (bV (by fun_prop) _ _)
  rw [f4 (bV (by fun_prop) _ _) (bV (by fun_prop) _ _), fW,fW] at hiN
  have h0 : ((2*k+3:ℕ):ℝ)*(∫ t in (-1:ℝ)..1,(1-t^2)^(k+1)) =
   ((2*k+2:ℕ):ℝ)*(∫ t in (-1:ℝ)..1,(1-t^2)^k):= by
   simp only [one_pow,even_two.neg_pow,sub_self,zero_pow (Nat.succ_ne_zero k),eJ] at hiN; linarith
  have hfC : ((2*(k+1)+1).factorial:ℝ) = ((2*k+3:ℕ):ℝ)*((2*k+2:ℕ):ℝ)*((2*k+1).factorial:ℝ):= by
   rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ];push_cast;ring
  have hk1 : ((k+1).factorial:ℝ)=((k+1:ℕ):ℝ)*(k.factorial:ℝ):= by
   rw [Nat.factorial_succ];push_cast;rfl
  have h2k2 : ((2*k+2:ℕ):ℝ)=2*((k+1:ℕ):ℝ):= by push_cast;ring
  have hfk : ((2*k+1).factorial:ℝ)≠0:= by positivity
  rw [ih,h2k2] at h0;rw [eq_div_iff (by positivity),hfC,hk1,h2k2,pow_succ 2 k]
  have h1 : ((2*k+3:ℕ):ℝ)*(∫ t in (-1:ℝ)..1,(1-t^2)^(k+1)) * ((2*k+1).factorial:ℝ) =
   2*((k+1:ℕ):ℝ)*(2*(2^k*(k.factorial:ℝ))^2):= by
   rw [h0,← gA,div_mul_cancel₀ _ hfk]
  calc (∫ t in (-1:ℝ)..1,(1-t^2)^(k+1))*(((2*k+3:ℕ):ℝ) *
        (2*((k+1:ℕ):ℝ))*((2*k+1).factorial:ℝ))
        = 2*((k+1:ℕ):ℝ)*(((2*k+3:ℕ):ℝ) *
         (∫ t in (-1:ℝ)..1,(1-t^2)^(k+1))*((2*k+1).factorial:ℝ)):= by ring
   _ = _:= by rw [h1];ring
private lemma cR :
  Tendsto (fun R : ℝ => ∫ u in (-R)..R, exp (-(u ^ 2 / 2)))
  atTop (nhds (√(2 * π))) := by
 let J:ℝ → ℝ:= fun R => ∫ u in (-R)..R,exp (-(u^2/2))
 let K:ℕ → ℝ:= fun m =>
  ∫ u in (-√(2*(m:ℝ)))..√(2*(m:ℝ)),(1-u^2/(2*(m:ℝ)))^m
 have hKl : Tendsto K atTop (nhds (√(2*π))):= by
  have hrA : Tendsto (fun m:ℕ=>(1:ℝ)/(1+1/(2*(m:ℝ)))) atTop (nhds 1):= by
   simpa only [e6,inv_one,one_div] using
    ((tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
     (en.const_mul_atTop eV))).inv₀ (by norm_num)
  have hst:=Stirling.tendsto_stirlingSeq_sqrt_pi
  have hst2 : Tendsto (fun m:ℕ=>Stirling.stirlingSeq (2*m)) atTop (nhds (√π)) :=
   hst.comp (tendsto_atTop_mono (fun m=> by omega : ∀ m,m≤2*m) tendsto_id)
  have hspp : 0<√π:=fy.mpr f0; have hcomb:=(hrA.mul_const (√2)).mul ((hst.pow 2).div hst2 hspp.ne')
  rw [show 1*√2*(√π^2/√π)=√(2*π) by
   rw [gQ eV.le,eY,sq,mul_div_cancel_right₀ _ hspp.ne']] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [d1 1] with m hm
  have hmp : 0<(m:ℝ):=ec.mpr hm;set a:=√(2*(m:ℝ))
  have hap : 0<a:=fy.mpr (by positivity);have hA2 : a^2=2*(m:ℝ):=fT (by positivity)
  have hcV : K m=a * ∫ t in (-1:ℝ)..1,(1-t^2)^m:= by
   have hs:=integral_comp_mul_right (fun u:ℝ=>(1-u^2/(2*(m:ℝ)))^m) hap.ne' (a := -1) (b:=1)
   simp only [neg_mul,eY,fb,f3,hA2, mul_div_cancel_right₀ _ (by positivity : 2*(m:ℝ)≠0)] at hs
   rw [hs,← ez,mul_inv_cancel₀ hap.ne',eY]
  rw [hcV,cQ];dsimp only [Function.comp_apply,Stirling.stirlingSeq]
  have hs4 : √(2*(2*(m:ℝ)))=√2*a:= by rw [←gQ eV.le]
  have hp2 : (((2*m:ℕ):ℝ)/exp 1)^(2*m)=(2^m*((m:ℝ)/exp 1)^m)^2:= by
   rw [show 2*m=m*2 by ring,gs,← f3];congr 1;push_cast;field_simp
  have hfn : (m.factorial:ℝ)≠0:= by positivity
  have hF2 : ((2*m).factorial:ℝ)≠0:= by positivity
  have hpm : ((m:ℝ)/exp 1)^m≠0:= by positivity
  have hs2 : √2≠0:=(fy.mpr eV).ne';dsimp only [Pi.div_apply]
  rw [Nat.factorial_succ (2*m),hp2];push_cast;rw [hs4];field_simp; rw [hA2,(fT eV.le : √2^2=2)];ring
 have hJm : ∀ {r s : ℝ},0≤r → r≤s → J r≤J s:= fun {r s} hr hrs=> by
  have hci : ∀ u v,IntervalIntegrable (fun x:ℝ=>exp (-(x^2/2)))
   MeasureTheory.volume u v:=(by fun_prop : Continuous _).intervalIntegrable
  have hsp : J s=(∫ u in (-s)..(-r),exp (-(u^2/2)))+J r + ∫ u in r..s,exp (-(u^2/2)):= by
   dsimp only [J]; rw [er (hci _ _) (hci _ _), er (hci _ _) (hci _ _)]
  have hi1 : 0 ≤ ∫ u in (-s)..(-r),exp (-(u^2/2)) := fV (by linarith) fun _ _=>(d3 _).le
  have hi2 : 0 ≤ ∫ u in r..s,exp (-(u^2/2)) := fV hrs fun _ _=>(d3 _).le; linarith
 have hKJ : ∀ m:ℕ,K m≤J (√(2*(m:ℝ))):= fun m=> by
  by_cases hm0 : m=0
  · subst hm0;simp [K,J]
  · have h2m : 0<2*(m:ℝ):=fr eV (ec.mpr (Nat.pos_of_ne_zero hm0))
    refine fk (by linarith [gM (2*(m:ℝ))]) (bV (by fun_prop) _ _)
     (bV (by fun_prop) _ _) fun u hu => ?_
    have hu2 : u^2≤2*(m:ℝ) := (sq_abs u ▸ b5 (fu u) (gj.mpr hu) 2).trans_eq (fT h2m.le)
    have h1e : 1-u^2/(2*(m:ℝ))≤exp (-(u^2/(2*(m:ℝ)))):= by
     linarith [eg (-(u^2/(2*(m:ℝ))))]
    refine (b5 (eE.mpr ((div_le_one h2m).mpr hu2)) h1e m).trans_eq ?_
    rw [←ea];congr 1;field_simp
 have hJu : ∀ R:ℝ,0<R → J R≤√(2*π):= fun R hR=> by
  have h0 : Tendsto (fun m : ℕ => -(R^4/(2*(m:ℝ)))) atTop (nhds 0):= by
   simpa using ((tendsto_const_nhds (x:=R^4)).div_atTop (en.const_mul_atTop eV)).neg
  have hlW : Tendsto (fun m:ℕ=>exp (-(R^4/(2*(m:ℝ))))*J R)
   atTop (nhds (J R)):= by simpa using ((continuous_exp.tendsto 0).comp h0).mul_const (J R)
  refine le_of_tendsto_of_tendsto hlW hKl ?_
  filter_upwards [d1 (Nat.floor (R^2)+1)] with m hm
  have hRm : R^2≤(m:ℝ):=(eN (R^2)).le.trans (by exact_mod_cast hm)
  have hmp : 0<(m:ℝ):=(fU hR 2).trans_le hRm;set a:=√(2*(m:ℝ))
  have hRa : R≤a:=gY hR.le ▸ fZ (by linarith)
  have h1 : exp (-(R^4/(2*(m:ℝ))))*J R ≤ ∫ u in (-R)..R,(1-u^2/(2*(m:ℝ)))^m:= by
   rw [←fW]; refine fk (by linarith) (bV (by fun_prop) _ _) (bV (by fun_prop) _ _) fun u hu => ?_
   set x:=u^2/(2*(m:ℝ));have huR : u^2≤R^2:=sq_abs u ▸ b5 (fu u) (gj.mpr hu) 2
   have hx1 : x≤1/2:=(eI (by positivity) eV).mpr (by linarith)
   have hex : exp (-x-2*x^2)≤1-x:= by
    rw [←exp_log (by linarith : 0<1-x)]
    exact ei.mpr (by linarith [(cf (by positivity) hx1).2])
   have hMx : 2*(m:ℝ)*x^2≤R^4/(2*(m:ℝ)):= by
    dsimp only [x]
    rw [show 2*(m:ℝ)*(u^2/(2*(m:ℝ)))^2=(u^2)^2/(2*(m:ℝ)) by
     field_simp,show R^4=(R^2)^2 by ring]
    exact b3 (b5 (ew u) huR 2) (by positivity)
   calc exp (-(R^4/(2*(m:ℝ))))*exp (-(u^2/2))
         ≤ exp (-((m:ℝ)*(x+2*x^2))):= by
          rw [←eP];refine ei.mpr ?_
          linarith [show (m:ℝ)*x=u^2/2 by dsimp only [x];field_simp]
    _ ≤ (1-x)^m:= by
     rw [show exp (-((m:ℝ)*(x+2*x^2)))=exp (-x-2*x^2)^m by
      rw [←ea];congr 1;ring]
     exact b5 (d3 _).le hex m
  have hnn : ∀ u∈Set.Icc (-a) a,0≤(1-u^2/(2*(m:ℝ)))^m:= fun u hu =>
   eL (eE.mpr ((div_le_one (by positivity)).mpr
    ((sq_abs u ▸ b5 (fu u) (gj.mpr hu) 2).trans_eq (fT (by positivity))))) m
  have hci : ∀ u v,IntervalIntegrable (fun x:ℝ=>(1-x^2/(2*(m:ℝ)))^m)
   MeasureTheory.volume u v:=(by fun_prop : Continuous _).intervalIntegrable
  have hsp : K m=(∫ u in (-a)..(-R),(1-u^2/(2*(m:ℝ)))^m) + (∫ u in (-R)..R,(1-u^2/(2*(m:ℝ)))^m) +
   ∫ u in R..a,(1-u^2/(2*(m:ℝ)))^m:= by
   dsimp only [K]; rw [er (hci _ _) (hci _ _), er (hci _ _) (hci _ _)]
  have hL : 0 ≤ ∫ u in (-a)..(-R),(1-u^2/(2*(m:ℝ)))^m :=
   fV (by linarith) fun u hu=>hnn u ⟨hu.1,by linarith [hu.2]⟩
  have hU : 0 ≤ ∫ u in R..a,(1-u^2/(2*(m:ℝ)))^m := fV hRa fun u hu=>hnn u ⟨by linarith [hu.1],hu.2⟩
  linarith
 rw [Metric.tendsto_atTop];intro δ hδ;rcases Metric.tendsto_atTop.mp hKl δ hδ with ⟨m,hm⟩
 refine ⟨max 1 (√(2*(m:ℝ))),fun R hR => ?_⟩
 have h1:=abs_lt.mp (dist_eq (K m) (√(2*π)) ▸ hm m le_rfl)
 have hlo : K m≤J R:=(hKJ m).trans (hJm (gM _) (le_of_max_le_right hR))
 have hhi : J R≤√(2*π):=hJu R (zero_lt_one.trans_le (le_of_max_le_left hR));rw [dist_eq,abs_lt]
 exact ⟨by linarith [h1.1],by linarith [hδ]⟩
private lemma cS (y : ℝ) :
  ‖Complex.exp (Complex.I * (y : ℂ)) -
  (1 + Complex.I * (y : ℂ) - ((y ^ 2 / 2 : ℝ) : ℂ))‖ ≤ |y| ^ 3 / 3 := by
 have hsb : ∀ t:ℝ,0≤t → |sin t-t| ≤ t^3/6:= fun t ht =>
  gj.mpr ⟨by linarith [cK ht],by linarith [sin_le ht,eL ht 3]⟩
 have hcb : ∀ t:ℝ,0≤t → |cos t-(1-t^2/2)| ≤ t^3/6:= fun t ht=> by
  have hm : MonotoneOn (fun s=>1-s^2/2+s^3/6-cos s) (Set.Ici 0) :=
   eC (gB 0) (by fun_prop)
    (fun _ _=>(by fun_prop : DifferentiableAt ℝ _ _).differentiableWithinAt) fun s hs=> by
     rw [gO] at hs; have hd : HasDerivAt (fun w=>1-w^2/2+w^3/6-cos w) (sin s-(s-s^2/2)) s :=
      (((((eX 2 s).div_const 2).const_sub 1).add
       ((eX 3 s).div_const 6)).sub (hasDerivAt_cos s)).congr_deriv (by ring)
     rw [hd.deriv];by_cases hs3 : s≤3
     · linarith [cK hs.le,show s^3≤3*s^2 by
        rw [show s^3=s^2*s by ring]
        linarith [bW hs3 (ew s)]]
     · linarith [neg_one_le_sin s,(by norm_num : (4:ℝ)=2^2).trans_le
        (b5 eV.le (by linarith : 2≤s-1) 2)]
  have h0:=hm (eS.mpr le_rfl) ht ht;norm_num at h0
  exact gj.mpr ⟨by linarith [cI ht,eL ht 3],by linarith⟩
 have hrc : |cos y-(1-y^2/2)| ≤ |y| ^ 3/6:= by simpa [cos_abs,sq_abs] using hcb |y| (fu y)
 have hrs : |sin y-y| ≤ |y| ^ 3/6:= by
  rcases le_total 0 y with hy | hy
  · simpa [abs_of_nonneg hy] using hsb y hy
  · have h:=hsb (-y) (neg_nonneg.mpr hy)
    rwa [sin_neg,show -sin y - -y = -(sin y-y) by ring,gy,← gC hy] at h
 refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
 have hre : (Complex.exp (Complex.I*(y:ℂ)) -
  (1+Complex.I*(y:ℂ)-((y^2/2:ℝ):ℂ))).re=cos y-(1-y^2/2):= by
  rw [e9 Complex.I,Complex.exp_mul_I]
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.one_re,Complex.ofReal_re,
   Complex.ofReal_im,Complex.cos_ofReal_re,Complex.sin_ofReal_im,Complex.I_re,Complex.I_im]
  ring
 have him : (Complex.exp (Complex.I*(y:ℂ)) - (1+Complex.I*(y:ℂ)-((y^2/2:ℝ):ℂ))).im=sin y-y:= by
  rw [e9 Complex.I,Complex.exp_mul_I]
  simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.one_im,Complex.ofReal_re,
   Complex.ofReal_im,Complex.cos_ofReal_im,Complex.sin_ofReal_re,Complex.I_re,Complex.I_im]
  ring
 rw [hre,him];linarith
private lemma cT {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
  (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
  ‖s.prod f - s.prod g‖ ≤ s.sum (fun i => ‖f i - g i‖) := by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert j t hj ih =>
  rw [prod_insert hj,prod_insert hj,sum_insert hj,show f j*t.prod f-g j*t.prod g =
   (f j-g j)*t.prod f+g j*(t.prod f-t.prod g) by ring]
  refine (norm_add_le _ _).trans (eM ?_ ?_)
  · rw [gR]
    exact b4 (norm_nonneg _) ((norm_prod _ _).le.trans
     (gV (fun _ _=>norm_nonneg _) fun i hi=>hf i (mem_insert_of_mem hi)))
  · rw [gR]
    exact (e4 (norm_nonneg _) (hg j (mem_insert_self j t))).trans
     (ih (fun i hi=>hf i (mem_insert_of_mem hi)) (fun i hi=>hg i (mem_insert_of_mem hi)))
private lemma cU {M : ℕ} (p : ℕ → ℝ) (v : ℕ → ℕ)
  (hp0 : ∀ m ≤ M, 0 ≤ p m) (hps : (range (M + 1)).sum p = 1)
  {θ r τT : ℝ} (hr : 0 < r) (hθ : |θ| ≤ r)
  (hτle : (range (M + 1)).sum (fun m =>
  p m * |(v m : ℝ) - (range (M + 1)).sum (fun j => p j * (v j : ℝ))| ^ 3) ≤ τT) :
  let μ := (range (M + 1)).sum fun m => p m * (v m : ℝ)
 let v2:=(range (M+1)).sum fun m=>p m*((v m:ℝ)-μ)^2
 let τ:=(range (M+1)).sum fun m=>p m * |(v m:ℝ)-μ| ^ 3
 ‖Complex.exp (-(Complex.I*((μ*θ:ℝ):ℂ))) *
  (range (M+1)).sum (fun m=>(p m:ℂ)*Complex.exp (Complex.I*((v m:ℝ)*θ:ℂ))) -
  (exp (-(v2*θ^2/2)):ℂ)‖ ≤
  (1/3)*(τ*r^3)+(1/2)*(τT*r^3)^(1/3:ℝ)*(τ*r^3):= by
 intro μ v2 τ
 have hpm : ∀ m∈range (M+1),0≤p m:= fun m hm=>hp0 m (Nat.le_of_lt_succ (d8.mp hm))
 have hσ2_nn : 0≤v2:=es fun m hm=>d7 (hpm m hm) (ew _)
 have hτ_nn : 0≤τ:=es fun m hm=>d7 (hpm m hm) (by positivity)
 have hτt_nn : 0≤τT:=hτ_nn.trans hτle
 set z:=Complex.exp (-(Complex.I*((μ*θ:ℝ):ℂ))) *
  (range (M+1)).sum (fun m=>(p m:ℂ)*Complex.exp (Complex.I*((v m:ℝ)*θ:ℂ)))
 have hcT : z-(1-((v2*θ^2/2:ℝ):ℂ))=(range (M+1)).sum fun m=>(p m:ℂ) *
  (Complex.exp (Complex.I*((((v m:ℝ)-μ)*θ:ℝ):ℂ)) - (1+Complex.I*((((v m:ℝ)-μ)*θ:ℝ):ℂ) -
   (((((v m:ℝ)-μ)*θ)^2/2:ℝ):ℂ))):= by
  have hs1 : (range (M+1)).sum (fun m=>(p m:ℂ))=1:= by exact_mod_cast hps
  have hs2 : (range (M+1)).sum (fun m=>(p m:ℂ)*(((v m:ℝ)-μ:ℝ):ℂ))=0:= by
   have : (range (M+1)).sum (fun m=>p m*((v m:ℝ)-μ))=0:= by
    simp_rw [go];rw [eu,← gr,hps,eY];exact sub_self μ
   exact_mod_cast this
  have hs3 : (range (M+1)).sum (fun m =>
   (p m:ℂ)*(((((v m:ℝ)-μ)*θ)^2/2:ℝ):ℂ)) =
   ((v2*θ^2/2:ℝ):ℂ):= by
   have : (range (M+1)).sum (fun m=>p m*((((v m:ℝ)-μ)*θ)^2/2)) = v2*θ^2/2:= by
    dsimp only [v2];rw [gr,sum_div];exact d5 rfl fun _ _=> by ring
   exact_mod_cast this
  have hMd : (range (M+1)).sum (fun m =>
   (p m:ℂ)*(Complex.I*((((v m:ℝ)-μ)*θ:ℝ):ℂ)))=0:= by
   rw [show (range (M+1)).sum (fun m =>
    (p m:ℂ)*(Complex.I*((((v m:ℝ)-μ)*θ:ℝ):ℂ))) =
    (Complex.I*(θ:ℂ))*(range (M+1)).sum (fun m =>
     (p m:ℂ)*(((v m:ℝ)-μ:ℝ):ℂ)) by
    rw [ed];exact d5 rfl fun _ _=> by push_cast;ring,hs2,eJ]
  have hex : (range (M+1)).sum (fun m =>
   (p m:ℂ)*Complex.exp (Complex.I*((((v m:ℝ)-μ)*θ:ℝ):ℂ)))=z:= by
   simp only [z,ed]; refine d5 rfl fun _ _ => ?_
   rw [mul_left_comm,← Complex.exp_add];congr 2;push_cast;ring
  simp_rw [go,eu,gu,el,eO];rw [hs1,hs3,hMd,e6,hex]
 have hc1 : ‖z-(1-((v2*θ^2/2:ℝ):ℂ))‖ ≤ (1/3)*(τ*r^3):= by
  rw [hcT]
  refine (norm_sum_le _ _).trans (((sum_le_sum (g:= fun m =>
   p m*(|((v m:ℝ)-μ)*θ| ^ 3/3)) fun m hm => ?_).trans_eq ?_).trans
   (bW (bW (b5 (fu θ) hθ 3) hτ_nn) (by norm_num)))
  · rw [gR,fR,ey (hpm m hm)]
    exact bW (cS _) (hpm m hm)
  · simp only [τ,ed,gr]
    exact d5 rfl fun _ _=> by rw [fs,f3];ring
 have hHd : v2^3≤τ^2:= by
  by_cases hτ0 : τ=0
  · have hall:=(sum_eq_zero_iff_of_nonneg fun m hm =>
     d7 (hpm m hm) (by positivity)).mp hτ0
    have hσ0 : v2=0:=fI fun m hm=> by
     rcases mul_eq_zero.mp (hall m hm) with h | h
     · simp [h]
     · simp [abs_eq_zero.mp (eq_zero_of_pow_eq_zero h)]
    simp [hσ0,hτ0]
  · have hτp : 0<τ:=lt_of_le_of_ne hτ_nn (Ne.symm hτ0)
    set L:ℝ:=τ^(1/3:ℝ);have hLp : 0<L:=gv hτp _
    have hL3 : L^3=τ:= by simp only [L,← eW,← fC hτp.le];norm_num
    have hy : ∀ a:ℝ,0≤a → a^2≤(2/3)*(a^3/L)+(1/3)*L^2:= fun a ha=> by
     have hp : 0≤(2*(a/L)^3+1-3*(a/L)^2)*(L^2/3):= by
      rw [show 2*(a/L)^3+1-3*(a/L)^2 = (a/L-1)^2*(2*(a/L)+1) by ring];positivity
     linarith [show (2*(a/L)^3+1-3*(a/L)^2)*(L^2/3) = (2/3)*(a^3/L)+(1/3)*L^2-a^2 by field_simp]
    have hle : v2≤L^2:= by
     refine (sum_le_sum (g:= fun m=>p m*((2/3)*(|(v m:ℝ)-μ| ^ 3/L) + (1/3)*L^2)) fun m hm=>bW
      (sq_abs ((v m:ℝ)-μ) ▸ hy _ (fu _)) (hpm m hm)).trans_eq ?_
     simp_rw [gu,el,← gr,hps,eY]
     rw [show (range (M+1)).sum (fun m=>p m*(2/3*(|(v m:ℝ)-μ| ^ 3/L))) = (2/3)*(τ/L) by
      simp only [τ,ed,sum_div];exact d5 rfl fun _ _=> by ring,← hL3]
     field_simp;ring
    exact (b5 hσ2_nn hle 3).trans_eq (by rw [←hL3];ring)
 have hc2 : ‖((1-v2*θ^2/2:ℝ):ℂ)-(exp (-(v2*θ^2/2)):ℂ)‖ ≤ (1/2)*(τT*r^3)^(1/3:ℝ)*(τ*r^3):= by
  set u:=v2*θ^2/2; have hu0 : 0≤u:= by positivity
  rw [←Complex.ofReal_sub,fR,fl,f7, d6 (by linarith [eg (-u)])]
  have h1 : u≤v2*r^2/2:=b3 (bW (sq_abs θ ▸ b5 (fu θ) hθ 2) hσ2_nn) eV.le
  have hu2 : u^2/2≤(1/2)*(v2*r^2)^2:= by linarith [b5 hu0 h1 2,ew (v2*r^2)]
  have hcub : ((v2*r^2)^2)^3≤((τT*r^3)^(1/3:ℝ)*(τ*r^3))^3:= by
   rw [f3 ((τT*r^3)^(1/3:ℝ)),← eW ((τT*r^3)^(1/3:ℝ)), ← fC (by positivity : 0≤τT*r^3)]
   norm_num
   calc ((v2*r^2)^2)^3=(v2^3)^2*r^12:= by ring
    _ ≤ (τ*r^3)*(τ*r^3)^3:=(bX
     (b5 (by positivity) hHd 2) (by positivity)).trans_eq (by ring)
    _ ≤ (τT*r^3)*(τ*r^3)^3:=bX
     (bX hτle (by positivity)) (by positivity)
  have hbase : (v2*r^2)^2≤(τT*r^3)^(1/3:ℝ)*(τ*r^3):= by
   by_contra hgt
   linarith [pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity) (by omega : 3≠0)]
  linarith [cd hu0]
 rw [show z-(exp (-(v2*θ^2/2)):ℂ)=(z-(1-((v2*θ^2/2:ℝ):ℂ))) +
  (((1-v2*θ^2/2:ℝ):ℂ)-(exp (-(v2*θ^2/2)):ℂ)) by push_cast;ring]
 exact (norm_add_le _ _).trans (eM hc1 hc2)
private lemma cV {I : Finset ℕ} {M : ℕ} (p : ℕ → ℕ → ℝ) (v : ℕ → ℕ → ℕ)
  {ε c0 θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hc0 : 0 < c0)
  (hp0 : ∀ k ∈ I, ∀ m ≤ M, 0 ≤ p k m)
  (hps : ∀ k ∈ I, (range (M + 1)).sum (p k) = 1) (hM1 : 1 ≤ M)
  (hSI : Icc (2 * (Nat.floor (1 / ε) + 1)) (20 * (Nat.floor (1 / ε) + 1)) ⊆ I)
  (hatom : ∀ k ∈ Icc (2 * (Nat.floor (1 / ε) + 1)) (20 * (Nat.floor (1 / ε) + 1)),
  v k 0 = 0 ∧ v k 1 = k ∧ c0 ≤ p k 0 ∧ c0 ≤ p k 1)
  (hlo : ε ^ (7 / 5 : ℝ) ≤ |θ|) (hhi : |θ| ≤ π) :
  ‖I.prod (fun k => (range (M + 1)).sum fun m =>
  (p k m : ℂ) * Complex.exp (Complex.I * ((v k m : ℝ) * θ : ℂ)))‖ ≤
  exp (-(c0 ^ 2 * ε ^ (-(1 / 5 : ℝ)))) := by
 set K:=Nat.floor (1/ε)+1
 have hKg : 1/ε<(K:ℝ):= by
  simpa only [K,Nat.cast_add,fB] using eN (1/ε)
 let φ:ℕ → ℂ:= fun k =>
  (range (M+1)).sum fun m=>(p k m:ℂ)*Complex.exp (Complex.I*((v k m:ℝ)*θ:ℂ))
 have hφ1 : ∀ k∈I,‖φ k‖ ≤ 1:= fun k hk=>(norm_sum_le _ _).trans_eq <| by
  rw [←hps k hk]; refine d5 rfl fun m hm => ?_
  rw [gR,fR, ey (hp0 k hk m (Nat.le_of_lt_succ (d8.mp hm))),
   show Complex.I*((v k m:ℝ)*θ:ℂ)=(((v k m:ℝ)*θ:ℝ):ℂ)*Complex.I by
    push_cast;ring,fz,eO]
 have hsub : ‖I.prod φ‖ ≤ (Icc (2*K) (20*K)).prod fun k=>‖φ k‖ := by
  rw [norm_prod,← prod_sdiff hSI]; exact e4 (gf fun _ _=>norm_nonneg _)
   (gV (fun _ _=>norm_nonneg _) fun k hk=>hφ1 k (sdiff_subset hk))
 have hu : range (M+1)={0,1} ∪ Icc 2 M:= by
  ext m;simp only [d8,mem_union,gl,fw,d2];omega
 have hd : Disjoint ({0,1} : Finset ℕ) (Icc 2 M):= by simp [disjoint_left]
 have hpt : ∀ k∈Icc (2*K) (20*K),‖φ k‖ ≤ exp (-(c0^2*(1-cos ((k:ℝ)*θ)))) := fun k hk=> by
  rcases hatom k hk with ⟨hv0,hv1,ha,hb⟩
  have hsp : φ k=(Icc 2 M).sum (fun m =>
   (p k m:ℂ)*Complex.exp (Complex.I*((v k m:ℝ)*θ:ℂ))) +
   ((p k 0:ℂ)+(p k 1:ℂ)*Complex.exp (Complex.I*((k:ℝ)*θ:ℂ))):= by
   dsimp only [φ];rw [hu,sum_union hd,sum_pair (by omega : (0:ℕ)≠1),hv0,hv1];simp [add_comm]
  have hsr : 1-(p k 0+p k 1)=(Icc 2 M).sum (p k):= by
   have hs:=hps k (hSI hk);rw [hu,sum_union hd,sum_pair (by omega : (0:ℕ)≠1)] at hs;linarith
  have hrn : ‖(Icc 2 M).sum fun m =>
   (p k m:ℂ)*Complex.exp (Complex.I*((v k m:ℝ)*θ:ℂ))‖ ≤
   1-(p k 0+p k 1):= by
   rw [hsr];refine (norm_sum_le _ _).trans_eq (d5 rfl fun m hm => ?_)
   rw [gR,fR,ey (hp0 k (hSI hk) m (d2.mp hm).2),
    show Complex.I*((v k m:ℝ)*θ:ℂ)=(((v k m:ℝ)*θ:ℝ):ℂ)*Complex.I by
     push_cast;ring,fz,eO]
  have hab : p k 0+p k 1≤1:= by
   linarith [sum_nonneg (s:=Icc 2 M) fun m hm=>hp0 k (hSI hk) m (d2.mp hm).2]
  rw [hsp];exact (norm_add_le _ _).trans ((eM hrn le_rfl).trans (cF hc0 ha hb hab k))
 have hlb:=cN (by omega : 1≤K) (Icc (2*K) (20*K))
  Subset.rfl (by simp) hhi
 have hge : ε^(-(1/5:ℝ))≤(Icc (2*K) (20*K)).sum fun k=>1-cos ((k:ℝ)*θ):= by
  split_ifs at hlb
  · have heq : ε^(-(1/5:ℝ))=(1/ε)^3*(ε^(7/5:ℝ))^2:= by
     rw [one_div ε,inv_pow,← eW ε,← gd hε.le, ← eW (ε^(7/5:ℝ)),← fC hε.le,← eZ hε];norm_num
    exact heq.trans_le ((em (b5 (by positivity) hKg.le 3)
     (sq_abs θ ▸ b5 (by positivity) hlo 2) (by positivity)
     (by positivity)).trans hlb)
  · exact ((fc hε hε1 (by norm_num : (-1:ℝ) ≤ -(1/5))).trans
     (by rw [gw,← one_div];linarith)).trans hlb
 refine (hsub.trans (pLP (fun _ _=>norm_nonneg _) hpt)).trans ?_
 rw [←exp_sum,sum_neg_distrib,← ed,← neg_mul]
 exact ei.mpr (by linarith [bW hge (ew c0)])
private lemma cW
    (I : ℕ → Finset ℕ) (Mmax : ℕ → ℕ)
    (prob : ℕ → ℕ → ℕ → ℝ) (val : ℕ → ℕ → ℕ → ℕ) (target : ℕ → ℕ)
    (hprob_nn : ∀ᶠ n in atTop, ∀ k ∈ I n, ∀ m ≤ Mmax n, 0 ≤ prob n k m)
    (hprob_sum : ∀ᶠ n in atTop, ∀ k ∈ I n, (range (Mmax n + 1)).sum (fun m => prob n k m) = 1)
    (hvar_lim : Tendsto (fun n : ℕ =>
      (saddleScale n) ^ 3 * (I n).sum (fun k =>
        let μk := (range (Mmax n + 1)).sum (fun m => prob n k m * (val n k m : ℝ))
        (range (Mmax n + 1)).sum (fun m => prob n k m * ((val n k m : ℝ) - μk) ^ 2)))
      atTop (nhds (π ^ 2 / 3)))
    (hmean_err : Tendsto (fun n : ℕ =>
      (saddleScale n) ^ (13 / 10 : ℝ) *
        |(target n : ℝ) - (I n).sum (fun k =>
          (range (Mmax n + 1)).sum (fun m => prob n k m * (val n k m : ℝ)))|)
      atTop (nhds 0))
    (hthird_err : Tendsto (fun n : ℕ =>
      (saddleScale n) ^ (41 / 10 : ℝ) * (I n).sum (fun k =>
        let μk := (range (Mmax n + 1)).sum (fun m => prob n k m * (val n k m : ℝ))
        (range (Mmax n + 1)).sum (fun m => prob n k m * |(val n k m : ℝ) - μk| ^ 3)))
      atTop (nhds 0))
    (c0 : ℝ) (hc0 : 0 < c0)
    (hsmooth : ∀ᶠ n in atTop,
      let K := Nat.floor (1 / saddleScale n) + 1
      1 ≤ Mmax n ∧ Icc (2 * K) (20 * K) ⊆ I n ∧ ∀ k ∈ Icc (2 * K) (20 * K),
          val n k 0 = 0 ∧ val n k 1 = k ∧ c0 ≤ prob n k 0 ∧ c0 ≤ prob n k 1) :
    Tendsto (fun n : ℕ =>
      (saddleScale n) ^ (-(3 / 2 : ℝ)) * ((1 / (2 * π) : ℝ) * (∫ θ in (-π)..Real.pi,
            Complex.exp (-(Complex.I * ((target n : ℝ) * θ : ℂ))) *
              (I n).prod (fun k => (range (Mmax n + 1)).sum (fun m =>
                (prob n k m : ℂ) * Complex.exp (Complex.I * ((val n k m : ℝ) * θ : ℂ))))).re))
      atTop (nhds (sqrt 3 / (π * sqrt (2 * π)))) := by
 have hεt:=b8;have hεp:=b9
 let mk:ℕ → ℕ → ℝ:= fun n k=>(range (Mmax n+1)).sum fun m=>prob n k m*(val n k m:ℝ)
 let vk:ℕ → ℕ → ℝ:= fun n k =>
  (range (Mmax n+1)).sum fun m=>prob n k m*((val n k m:ℝ)-mk n k)^2
 let tk:ℕ → ℕ → ℝ:= fun n k =>
  (range (Mmax n+1)).sum fun m=>prob n k m * |(val n k m:ℝ)-mk n k| ^ 3
 let v2:ℕ → ℝ:= fun n=>(I n).sum (vk n)
 let σ:ℕ → ℝ:= fun n=>√(v2 n)
 let τT:ℕ → ℝ:= fun n=>(I n).sum (tk n)
 let r0:ℕ → ℝ:= fun n=>saddleScale n^(7/5:ℝ)
 let φ:ℕ → ℕ → ℝ → ℂ:= fun n k θ=>(range (Mmax n+1)).sum fun m =>
  (prob n k m:ℂ)*Complex.exp (Complex.I*((val n k m:ℝ)*θ:ℂ))
 let Φ:ℕ → ℝ → ℂ:= fun n θ=>(I n).prod fun k=>φ n k θ
 have hcP : 0<π/√3:= by positivity
 have hσl : Tendsto (fun n:ℕ=>saddleScale n^(3/2:ℝ)*σ n) atTop (nhds (π/√3)):= by
  have hs:=(continuous_sqrt.tendsto _).comp hvar_lim; rw [sqrt_div (ew _),gY f0.le] at hs
  exact hs.congr' (by
   filter_upwards [hεp] with n hε
   simp only [Function.comp_apply,σ,v2,vk,mk]
   rw [gQ (by positivity),fN,← eW (saddleScale n),← fC hε.le]
   norm_num)
 have hσP : ∀ᶠ n in atTop,0<σ n:= by
  filter_upwards [hεp,hσl.eventually (lt_mem_nhds (half_lt_self hcP))] with n hε hgt
  have hgt : 0<saddleScale n^(3/2:ℝ)*σ n:=(gm hcP).trans hgt
  exact pos_of_mul_pos_right hgt (by positivity)
 have hgS : Tendsto (fun n:ℕ=>σ n * ∫ θ in (-r0 n)..r0 n,exp (-(v2 n*θ^2/2)))
  atTop (nhds (√(2*π))):= by
  have htP : Tendsto (fun n:ℕ=>σ n*r0 n) atTop atTop:= by
   refine tendsto_atTop_mono' _ ?_ ((cb (by norm_num : (0:ℝ)<1/10)).const_mul_atTop (gm hcP))
   filter_upwards [hεp,hσl.eventually (lt_mem_nhds (half_lt_self hcP))] with n hε hgt
   rw [show σ n*r0 n = (saddleScale n^(3/2:ℝ)*σ n)*saddleScale n^(-(1/10:ℝ)) by
    dsimp only [r0];rw [e9 _ (σ n),ez,← eZ hε];norm_num]
   exact bX hgt.le (by positivity)
  refine (cR.comp htP).congr' ?_
  filter_upwards [hσP,hprob_nn] with n hσp hN
  have hnn : 0≤v2 n:=es fun k hk=>es fun m hm =>
   d7 (hN k hk m (Nat.le_of_lt_succ (d8.mp hm))) (ew _)
  have hsc:=integral_comp_mul_left (fun u:ℝ=>exp (-(u^2/2))) hσp.ne' (a := -r0 n) (b:=r0 n)
  simp only [mul_neg,fb,f3] at hsc;rw [(fT hnn : σ n^2=v2 n)] at hsc
  dsimp only [Function.comp_apply];rw [hsc,← ez,mul_inv_cancel₀ hσp.ne',eY]
 have hcT : Tendsto (fun n:ℕ=>σ n * ∫ θ in (-r0 n)..r0 n,
  ‖Complex.exp (-(Complex.I*((target n:ℝ)*θ:ℂ)))*Φ n θ -
   (exp (-(v2 n*θ^2/2)):ℂ)‖) atTop (nhds 0):= by
  let η:ℕ → ℝ:= fun n=>r0 n * |(target n:ℝ)-(I n).sum (mk n)| +
   (1/3)*(τT n*r0 n^3)+(1/2)*(τT n*r0 n^3)^(4/3:ℝ)
  have ht1 : Tendsto (fun n : ℕ =>
   saddleScale n^(-(1/10:ℝ))*(r0 n * |(target n:ℝ)-(I n).sum (mk n)|))
   atTop (nhds 0):=hmean_err.congr' (by
   filter_upwards [hεp] with n hε
   simp only [r0,mk,← ez,← eZ hε];norm_num)
  have ht2 : Tendsto (fun n:ℕ=>saddleScale n^(-(1/10:ℝ))*(τT n*r0 n^3))
   atTop (nhds 0):=hthird_err.congr' (by
   filter_upwards [hεp] with n hε
   dsimp only [r0,τT,tk,mk]
   rw [←eW (saddleScale n^(7/5:ℝ)),← fC hε.le,mul_left_comm, ← eZ hε,e9];norm_num)
  have ht3 : Tendsto (fun n : ℕ =>
   saddleScale n^(-(1/10:ℝ))*(τT n*r0 n^3)^(4/3:ℝ)) atTop (nhds 0):= by
   have hp:=((continuousAt_rpow_const 0 (4/3) (Or.inr (by norm_num))).tendsto).comp ht2
   rw [zero_rpow (by norm_num)] at hp;have hmp:=(ca (by norm_num : (0:ℝ)<1/30)).mul hp
   rw [eJ] at hmp;refine hmp.congr' ?_
   filter_upwards [hεp,hprob_nn] with n hε hN
   have hnn : 0≤τT n*r0 n^3:=d7 (es fun k hk =>
    es fun m hm=>d7 (hN k hk m (Nat.le_of_lt_succ (d8.mp hm))) (by positivity)) (by positivity)
   dsimp only [Function.comp_apply]
   rw [mul_rpow (by positivity) hnn,← ez,← fC hε.le,← eZ hε];norm_num
  have hs3 : Tendsto (fun n:ℕ=>saddleScale n^(-(1/10:ℝ))*η n) atTop (nhds 0):= by
   have h:=(ht1.add (ht2.const_mul (1/3))).add (ht3.const_mul (1/2)); simp only [eJ,e6] at h
   exact h.congr fun _=> by dsimp only [η];ring
  have hMj : Tendsto (fun n:ℕ=>2*(σ n*r0 n)*η n) atTop (nhds 0):= by
   have h:=(hσl.const_mul 2).mul hs3;rw [eJ] at h
   exact h.congr' (by
    filter_upwards [hεp] with n hε
    dsimp only [r0]
    rw [show saddleScale n^(7/5:ℝ) = saddleScale n^(3/2:ℝ)*saddleScale n^(-(1/10:ℝ)) by
     rw [←eZ hε];norm_num];ring)
  refine eb ?_ hMj
  filter_upwards [hεp,hσP,hprob_nn,hprob_sum] with n hε hσp hN hpsum
  have hΘ : 0<r0 n:=gv hε _
  have hpt : ∀ θ∈Set.Icc (-r0 n) (r0 n),‖Complex.exp (-(Complex.I*((target n:ℝ)*θ:ℂ)))*Φ n θ -
   (exp (-(v2 n*θ^2/2)):ℂ)‖ ≤ η n:= fun θ hθ=> by
   have hA : |θ| ≤ r0 n:=gj.mpr hθ
   let ψk:ℕ → ℂ:= fun k=>Complex.exp (-(Complex.I*((mk n k*θ:ℝ):ℂ)))*φ n k θ
   have hsp : Complex.exp (-(Complex.I*((target n:ℝ)*θ:ℂ)))*Φ n θ - (exp (-(v2 n*θ^2/2)):ℂ) =
    (Complex.exp (Complex.I*((((I n).sum (mk n)-(target n:ℝ))*θ:ℝ):ℂ))-1) * (I n).prod ψk +
    ((I n).prod ψk-(I n).prod fun k=>(exp (-(vk n k*θ^2/2)):ℂ)):= by
    have h1 : (I n).prod ψk = Complex.exp (-(Complex.I*(((I n).sum (mk n)*θ:ℝ):ℂ)))*Φ n θ:= by
     simp only [ψk,Φ,fX,← Complex.exp_sum,gr]; congr 1;push_cast;rw [sum_neg_distrib,← ed]
    have h2 : ((I n).prod fun k=>(exp (-(vk n k*θ^2/2)):ℂ)) = (exp (-(v2 n*θ^2/2)):ℂ):= by
     rw [←Complex.ofReal_prod,← exp_sum,sum_neg_distrib,← sum_div,← gr]
    rw [h1,h2,sub_mul,eY,← ez (Complex.exp _),← Complex.exp_add,
     show Complex.I*((((I n).sum (mk n)-(target n:ℝ))*θ:ℝ):ℂ) +
      -(Complex.I*(((I n).sum (mk n)*θ:ℝ):ℂ)) =
      -(Complex.I*((target n:ℝ)*θ:ℂ)) by push_cast;ring]
    ring
   have hψ1 : ∀ k∈I n,‖ψk k‖ ≤ 1:= fun k hk=> by
    dsimp only [ψk]
    rw [gR,show -(Complex.I*((mk n k*θ:ℝ):ℂ)) = ((-(mk n k*θ):ℝ):ℂ)*Complex.I by push_cast;ring,
     fz,eY]
    refine (norm_sum_le _ _).trans_eq ?_
    rw [←hpsum k hk]; refine d5 rfl fun m hm => ?_
    rw [gR,fR, ey (hN k hk m (Nat.le_of_lt_succ (d8.mp hm))),
     show Complex.I*((val n k m:ℝ)*θ:ℂ) = (((val n k m:ℝ)*θ:ℝ):ℂ)*Complex.I by push_cast;ring,
     fz,eO]
   have hb1 : ‖(Complex.exp (Complex.I *
    ((((I n).sum (mk n)-(target n:ℝ))*θ:ℝ):ℂ))-1)*(I n).prod ψk‖ ≤
    r0 n * |(target n:ℝ)-(I n).sum (mk n)| := by
    rw [gR,e9 Complex.I]
    refine (b4 (norm_nonneg _) ((norm_prod _ _).le.trans (gV (fun _ _=>norm_nonneg _) hψ1))).trans
     ((cO _).trans ?_)
    rw [fs,f7,e9];exact bX hA (fu _)
   have hg1 : ∀ k∈I n,‖(exp (-(vk n k*θ^2/2)):ℂ)‖ ≤ 1:= fun k hk=> by
    rw [fR,ey (d3 _).le]; have : 0≤vk n k:=es fun m hm =>
     d7 (hN k hk m (Nat.le_of_lt_succ (d8.mp hm))) (ew _)
    exact e5.mpr (by linarith [show 0≤vk n k*θ^2/2 by positivity])
   have hb2 : ‖(I n).prod ψk-(I n).prod fun k=>(exp (-(vk n k*θ^2/2)):ℂ)‖ ≤
    (1/3)*(τT n*r0 n^3)+(1/2)*(τT n*r0 n^3)^(4/3:ℝ):= by
    have hτ : ∀ k∈I n,0≤tk n k:= fun k hk=>es fun m hm =>
     d7 (hN k hk m (Nat.le_of_lt_succ (d8.mp hm))) (by positivity)
    refine (cT (I n) _ _ hψ1 hg1).trans
     ((ee fun k hk=>cU (prob n k) (val n k) (hN k hk) (hpsum k hk) hΘ hA (gS hτ hk)).trans_eq ?_)
    simp_rw [←ez];rw [el,← gr,← ed,← gr,← ed]
    let X:=τT n*r0 n^3
    have hX : X^(1/3:ℝ)*X=X^(4/3:ℝ):= by
     rcases eq_or_lt_of_le (d7 (es hτ) (by positivity) : 0≤X) with h0 | hp
     · change 0=X at h0;rw [←h0,eJ,zero_rpow (by norm_num)]
     · simpa only [rpow_one,show (1/3:ℝ)+1=4/3 by norm_num] using (eZ hp (1/3:ℝ) 1).symm
    calc 1/3*((I n).sum (tk n))*r0 n^3 +
          1/2*X^(1/3:ℝ)*((I n).sum (tk n))*r0 n^3
          = 1/3*X+1/2*(X^(1/3:ℝ)*X):= by dsimp only [X,τT];ring
     _ = _:= by rw [hX];dsimp only [X];ring
   rw [hsp];exact (norm_add_le _ _).trans (by dsimp only [η];linarith)
  rw [ey (d7 hσp.le (fV (by linarith) fun _ _=>norm_nonneg _))]
  have hm:=bW (fk (by linarith) (bV (by fun_prop) _ _) eQ hpt) hσp.le
  simp only [integral_const,fb,show r0 n - -r0 n=2*r0 n by ring] at hm;linarith
 have hmN : Tendsto (fun n:ℕ=>σ n*((∫ θ in (-π)..(-r0 n),‖Φ n θ‖) +
  ∫ θ in r0 n..π,‖Φ n θ‖)) atTop (nhds 0):= by
  have hdC : Tendsto (fun n : ℕ =>
   2*π*σ n*exp (-(c0^2*saddleScale n^(-(1/5:ℝ))))) atTop (nhds 0):= by
   have hd:=((eF 8).comp
    ((cb (by norm_num : (0:ℝ)<1/5)).const_mul_atTop (by positivity : 0<c0^2))).const_mul
    (4*π*(π/√3)/(c0^2)^8)
   rw [eJ] at hd;refine eb ?_ hd
   filter_upwards [hεp,hεt.eventually (gt_mem_nhds zero_lt_one),hσP,
    hσl.eventually (gt_mem_nhds (lt_two_mul_self hcP))] with n hε hε1 hσp hlt
   rw [ey (by positivity)];dsimp only [Function.comp_apply]
   have hp8 : (c0^2*saddleScale n^(-(1/5:ℝ)))^8 = (c0^2)^8*saddleScale n^(-(8/5:ℝ)):= by
    rw [f3,← eW (saddleScale n^_),← fC hε.le];norm_num
   rw [hp8]; have hσu : σ n≤2*(π/√3)*saddleScale n^(-(8/5:ℝ)):= by
    have hm:=bW hlt.le (by positivity : 0≤saddleScale n^(-(3/2:ℝ)))
    rw [←ez,← eZ hε,fJ,rpow_zero,eY,e9] at hm
    exact hm.trans (bW (fc hε hε1.le (by norm_num)) (by positivity))
   exact (bX (bW hσu (by positivity))
    (d3 _).le).trans_eq (by
     have h1 : 4*π*(π/√3)/(c0^2)^8*(c0^2)^8 = 4*π*(π/√3):=div_mul_cancel₀ _ (by positivity)
     linear_combination -h1*(saddleScale n^(-(8/5:ℝ)) * exp (-(c0^2*saddleScale n^(-(1/5:ℝ))))))
  refine eb ?_ hdC
  filter_upwards [hεp,hεt.eventually (gt_mem_nhds zero_lt_one),hσP,hprob_nn,
   hprob_sum,hsmooth] with n hε hε1 hσp hN hpsum ⟨hM1,hSI,hatom⟩
  have hθp : 0<r0 n:=gv hε _
  have hπ : r0 n≤π := (rpow_le_one hε.le hε1.le (by norm_num)).trans (by linarith [b7])
  set B:=exp (-(c0^2*saddleScale n^(-(1/5:ℝ))))
  have hmb (a b:ℝ) (hab : a≤b) (hd : b-a≤π) (hI : ∀ θ∈Set.Icc a b,r0 n ≤ |θ| ∧ |θ| ≤ π) :
   (∫ θ in a..b,‖Φ n θ‖)≤π*B:= by
   have hm:=integral_mono_on (a:=a) (b:=b) (f:= fun θ=>‖Φ n θ‖) (g:= fun _=>B) hab
    (bV (by fun_prop) _ _) eQ
    fun θ hθ=>cV (prob n) (val n) hε hε1.le hc0 hN hpsum hM1 hSI hatom (hI θ hθ).1 (hI θ hθ).2
   rw [integral_const,fb] at hm;exact hm.trans (bX hd (d3 _).le)
  have hiL:=hmb (-π) (-r0 n) (by linarith) (by linarith) fun θ ⟨h1,h2⟩=> by
   rw [gC (by linarith)];exact ⟨by linarith,by linarith⟩
  have hiR:=hmb (r0 n) π hπ (by linarith) fun θ ⟨h1,h2⟩=> by
   rw [d6 (by linarith)];exact ⟨h1,h2⟩
  rw [ey (d7 hσp.le (add_nonneg (fV (by linarith) fun _ _=>norm_nonneg _)
   (fV hπ fun _ _=>norm_nonneg _)))]
  linarith [bW (eM hiL hiR) hσp.le]
 have hd0 : Tendsto (fun n:ℕ=>σ n*((∫ θ in (-π)..π,
  Complex.exp (-(Complex.I*((target n:ℝ)*θ:ℂ)))*Φ n θ).re -
  ∫ θ in (-r0 n)..r0 n,exp (-(v2 n*θ^2/2)))) atTop (nhds 0):= by
  refine eb ?_ (by simpa only [e6] using hcT.add hmN)
  filter_upwards [hεp,hεt.eventually (gt_mem_nhds zero_lt_one),hσP] with n hε hε1 hσp
  have hθp : 0<r0 n:=gv hε _
  have hπ : r0 n≤π := (rpow_le_one hε.le hε1.le (by norm_num)).trans (by linarith [b7])
  let F:ℝ → ℂ:= fun θ=>Complex.exp (-(Complex.I*((target n:ℝ)*θ:ℂ)))*Φ n θ
  have hcF : Continuous F:= by fun_prop
  have hsp : (∫ θ in (-π)..π,F θ)=(∫ θ in (-π)..(-r0 n),F θ) +
   (∫ θ in (-r0 n)..r0 n,F θ) + ∫ θ in r0 n..π,F θ:= by
   have hi (u v:ℝ):=hcF.intervalIntegrable (μ:=MeasureTheory.volume) u v
   rw [er (hi _ _) (hi _ _), er (hi _ _) (hi _ _)]
  have hRg : (∫ θ in (-r0 n)..r0 n,(exp (-(v2 n*θ^2/2)):ℂ)).re =
   ∫ θ in (-r0 n)..r0 n,exp (-(v2 n*θ^2/2)):= by
   rw [intervalIntegral.integral_ofReal];simp
  have hbC : |((∫ θ in (-r0 n)..r0 n,F θ) - ∫ θ in (-r0 n)..r0 n,(exp (-(v2 n*θ^2/2)):ℂ)).re| ≤
   ∫ θ in (-r0 n)..r0 n,‖F θ-(exp (-(v2 n*θ^2/2)):ℂ)‖ := by
   rw [←f4 (hcF.intervalIntegrable _ _) (bV (by fun_prop) _ _)]
   exact (Complex.abs_re_le_norm _).trans (gI (by linarith))
  have hbm : ∀ a b:ℝ,a≤b → |(∫ θ in a..b,F θ).re| ≤ ∫ θ in a..b,‖Φ n θ‖ :=
   fun a b hab=>(Complex.abs_re_le_norm _).trans
    ((gI hab).trans_eq (gK fun θ _=> by
     dsimp only [F]
     rw [gR,show -(Complex.I*((target n:ℝ)*θ:ℂ)) =
      ((-(target n:ℝ)*θ:ℝ):ℂ)*Complex.I by push_cast;ring,
      fz,eY]))
  rw [fl,fs,eR hσp];change σ n * |(∫ θ in (-π)..π,F θ).re-_| ≤ _
  have hre (a b c d:ℂ) : (a+b+c).re-d.re=(b-d).re+a.re+c.re:= by
   simp only [Complex.add_re,Complex.sub_re];ring
  rw [hsp,← hRg,hre]; have htr:=((e7 _ _).trans (eM (e7 _ _) le_rfl)).trans
   (eM (eM hbC (hbm (-π) (-r0 n) (by linarith))) (hbm (r0 n) π hπ))
  exact (bW htr hσp.le).trans_eq (by dsimp only [F];ring)
 have hsc : Tendsto (fun n:ℕ=>1/(2*π)*(σ n * (∫ θ in (-π)..π,
  Complex.exp (-(Complex.I*((target n:ℝ)*θ:ℂ)))*Φ n θ).re))
  atTop (nhds (1/(2*π)*(0+√(2*π)))) :=
  ((hd0.add hgS).const_mul (1/(2*π))).congr fun _=> by ring
 have hfN:=hsc.div hσl hcP.ne'
 rw [show 1/(2*π)*(0+√(2*π))/(π/√3) = √3/(π*√(2*π)) by
  have : √(2*π)≠0:= by positivity
  have:=f0.ne'
  field_simp;rw [gH,mul_self_sqrt (by positivity)]] at hfN
 refine hfN.congr' ?_
 filter_upwards [hεp,hσP] with n hε hσp
 have : σ n≠0:=hσp.ne';have : saddleScale n^(3/2:ℝ)≠0:=(gv hε _).ne'
 have heq : (∫ θ in (-π)..π,Complex.exp (-(Complex.I*((target n:ℝ)*θ:ℂ)))*Φ n θ) =
  ∫ θ in (-π)..π,Complex.exp (-(Complex.I*(target n:ℂ)*(θ:ℂ))) *
   (I n).prod (fun k=>(range (Mmax n+1)).sum fun m =>
    (prob n k m:ℂ)*Complex.exp (Complex.I*(θ:ℂ)*(val n k m:ℂ))) :=
  gK fun θ _=> by
   dsimp only [Φ,φ];congr 1
   · congr 1;push_cast;ring
   · exact fF rfl fun _ _=>d5 rfl fun _ _=> by congr 2;push_cast;ring
 dsimp only [Pi.div_apply];rw [heq,gd hε.le];field_simp

/-- Exact reduced-weight unit-free decomposition `a(n) + e(n) = atilde(n)` and explicit bounds
`atilde(n) <= (n + 1) * exp(pi * sqrt(2*n/3))`, `e(n) <= 4 * (n + 1)^2 * exp(2*pi*sqrt(n)/3)`. -/
theorem a403226_reduced_weight_decomposition (n : ℕ) :
    collisionDefect n ≤ reducedCoreCount n ∧
      a403226 n + collisionDefect n = reducedCoreCount n ∧
      (reducedCoreCount n : ℝ) ≤
        ((n : ℝ) + 1) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) ∧
      (collisionDefect n : ℝ) ≤
        4 * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * Real.pi * Real.sqrt (n : ℝ) / 3) := by
  have heq := aO n; exact ⟨by omega, heq, a3 n, ba n⟩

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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b n hbn
    simp only [linearMultPartitionCount, Nat.cast_zero, zero_mul, gH]; split_ifs with hlt
    · rfl
    · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ heq => ?_)
      have hle := aq p; have : b.toNat < n := by omega
      omega
  · intro b n hb
    simp only [linearMultPartitionCount, fB, eY]; split_ifs with hlt
    · rfl
    · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ heq => ?_)
      have hle := aq p; have : ((n : ℤ) + b).toNat < n := by omega
      omega
  · intro b n h2b
    unfold linearMultPartitionCount; rw [if_neg (by omega)]
    have hnb : (((1 : ℕ) : ℤ) * (n : ℤ) + (b : ℤ)).toNat = n + b := by omega
    rw [show (univ.filter fun p : Nat.Partition (((1 : ℕ) : ℤ) * (n : ℤ) + (b : ℤ)).toNat =>
      distinctMultSum p = n).card =
      (univ.filter fun p : Nat.Partition (n + b) => distinctMultSum p = n).card by rw [hnb]]
    have hgen := aN (n + b) n (by omega)
    rw [show n + b - n = b by omega] at hgen
    have hEm0 : ((range (2 * b + 1)).sum fun m => (univ.filter fun q : Nat.Partition m =>
          1 ∉ q.parts ∧ reducedWeight q = b ∧
            (n < distinctMultSum q ∨ n - distinctMultSum q ∈ distinctMultSet q)).card) = 0 :=
      fI fun m _ => Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun q _ ⟨h1, hrw, hcond⟩ => by
          have hRb : distinctMultSum q ≤ b := hrw ▸ av h1; rcases hcond with hlt | hmem
          · omega
          · have := ad hmem; omega)
    have hEp0 : ((range (n + b)).sum fun m => (univ.filter fun q : Nat.Partition m =>
          1 ∉ q.parts ∧ distinctMultSum q = n ∧ n + b - m ∈ distinctMultSet q).card) = 0 :=
      fI fun m hm => Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun q _ ⟨h1, hR, _⟩ => by
          have := ar h1
          have := d8.mp hm; omega)
    rw [hEm0, hEp0, e6, e6] at hgen; exact hgen
  · intro n
    have hrc0 : reducedCoreCount 0 = 1 := by
      simp only [reducedCoreCount, eJ, gH, Finset.range_one, Finset.sum_singleton]
      have huniq : (univ.filter fun p : Nat.Partition 0 =>
          1 ∉ p.parts ∧ reducedWeight p = 0) = univ :=
        Finset.filter_true_of_mem fun p _ => by
          have hz := Multiset.sum_eq_zero_iff.mp p.parts_sum; have hp0 : p.parts = 0 :=
            Multiset.eq_zero_of_forall_notMem fun k hk => (p.parts_pos hk).ne' (hz k hk)
          rw [reducedWeight, distinctMultSum, distinctMultSet, hp0]; simp
      rw [huniq, card_univ]; exact Fintype.card_unique
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · change (if ((1 : ℕ) : ℤ) * ((0 : ℕ) : ℤ) + 0 < 0 then 0 else _) = 1
      rw [if_neg (by omega)]
      have htn0 : (((1 : ℕ) : ℤ) * ((0 : ℕ) : ℤ) + 0).toNat = 0 := rfl
      rw [htn0, Finset.filter_true_of_mem fun (p : Nat.Partition 0) _ =>
        Nat.eq_zero_of_le_zero (aq p), card_univ]
      exact Fintype.card_unique
    · have hgen := aN n n le_rfl
      unfold linearMultPartitionCount; rw [if_neg (by omega)]
      have htn : (((1 : ℕ) : ℤ) * (n : ℤ) + 0).toNat = n := by omega
      rw [show (univ.filter fun p : Nat.Partition (((1 : ℕ) : ℤ) * (n : ℤ) + 0).toNat =>
        distinctMultSum p = n).card =
        (univ.filter fun p : Nat.Partition n => distinctMultSum p = n).card by rw [htn]]
      rw [Nat.sub_self, hrc0] at hgen
      have hEm0 : ((range (2 * 0 + 1)).sum fun m => (univ.filter fun q : Nat.Partition m =>
            1 ∉ q.parts ∧ reducedWeight q = 0 ∧
              (n < distinctMultSum q ∨ n - distinctMultSum q ∈ distinctMultSet q)).card) = 0 :=
        fI fun m hm => Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun q _ ⟨_, _, hcond⟩ => by
            have hm0 : m = 0 := by have := d8.mp hm; omega
            subst hm0; have hR0 : distinctMultSum q = 0 := Nat.eq_zero_of_le_zero (aq q)
            have hset0 : distinctMultSet q = ∅ := by
              ext r; simp only [aa, Finset.notMem_empty, iff_false, not_and]; intro hr ⟨k, hk⟩
              have hkm : k ∈ q.parts := fq.mp (by omega)
              have hkp := q.parts_pos hkm; have hks := q.parts_sum ▸ Multiset.le_sum_of_mem hkm
              omega
            rcases hcond with hlt | hmem
            · omega
            · rw [hset0] at hmem; exact Finset.notMem_empty _ hmem)
      have hEp0 : ((range n).sum fun m => (univ.filter fun q : Nat.Partition m =>
            1 ∉ q.parts ∧ distinctMultSum q = n ∧ n - m ∈ distinctMultSet q).card) = 0 :=
        fI fun m hm => Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun q _ ⟨h1, hR, _⟩ => by
            have := ar h1
            have := d8.mp hm; omega)
      rw [hEm0, hEp0, e6, e6] at hgen; exact hgen
  · intro b hb
    unfold linearMultPartitionCount; rw [if_neg (by omega)]
    have htn : (((1 : ℕ) : ℤ) * ((2 * b : ℕ) : ℤ) + (b : ℤ)).toNat = 2 * b + b := by omega
    rw [show (univ.filter fun p : Nat.Partition (((1 : ℕ) : ℤ) * ((2 * b : ℕ) : ℤ) +
      (b : ℤ)).toNat =>
      distinctMultSum p = 2 * b).card =
      (univ.filter fun p : Nat.Partition (2 * b + b) => distinctMultSum p = 2 * b).card by rw [htn]]
    have hgen := aN (2 * b + b) (2 * b) (by omega)
    rw [show 2 * b + b - 2 * b = b by omega] at hgen
    have hEp0 : ((range (2 * b + b)).sum fun m => (univ.filter fun q : Nat.Partition m =>
          1 ∉ q.parts ∧ distinctMultSum q = 2 * b ∧ 2 * b + b - m ∈ distinctMultSet q).card) = 0 :=
      fI fun m hm => Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun q _ ⟨h1, hR, _⟩ => by
          have := ar h1
          have := d8.mp hm; omega)
    have hEm1 : ((range (2 * b + 1)).sum fun m => (univ.filter fun q : Nat.Partition m =>
          1 ∉ q.parts ∧ reducedWeight q = b ∧ (2 * b < distinctMultSum q ∨
              2 * b - distinctMultSum q ∈ distinctMultSet q)).card) = 1 := by
      set S : Finset (Σ m : ℕ, Nat.Partition m) := (range (2 * b + 1)).sigma fun m =>
          univ.filter fun q : Nat.Partition m => 1 ∉ q.parts ∧ reducedWeight q = b ∧
              (2 * b < distinctMultSum q ∨ 2 * b - distinctMultSum q ∈ distinctMultSet q)
      rw [← card_sigma]
      let q0 : Nat.Partition (2 * b) := ⟨Multiset.replicate b 2,
          fun hk => by rw [Multiset.eq_of_mem_replicate hk]; omega,
          by rw [f9, fb]; ring⟩
      have hS_eq : S = {⟨2 * b, q0⟩} := by
        ext ⟨m, q⟩
        simp only [S, mem_sigma, d8, dZ, gp, true_and, fw]; constructor
        · rintro ⟨_, h1, hrw, hlt | hmem⟩
          · have := hrw ▸ av h1; omega
          · have hge := ad hmem
            have hle := hrw ▸ av h1; have hReq : distinctMultSum q = reducedWeight q := by omega
            have hrep := ax h1 hReq; rw [hrw] at hrep; have hm_eq : m = 2 * b := by
              rw [← q.parts_sum, hrep, f9, fb]; ring
            refine Sigma.ext hm_eq ?_
            cases hm_eq
            exact heq_of_eq (Nat.Partition.ext hrep)
        · intro hsig; cases hsig
          have h1 : 1 ∉ q0.parts := fun h => absurd (Multiset.eq_of_mem_replicate h) (by omega)
          have hdms : distinctMultSet q0 = {b} := by
            ext r; simp only [distinctMultSet, q0, gT, ek,
              Multiset.mem_replicate, ne_eq, show b ≠ 0 by omega, not_false_eq_true, true_and,
              fw]
            constructor
            · rintro ⟨k, rfl, rfl⟩; exact Multiset.count_replicate_self 2 b
            · rintro ⟨⟩; exact ⟨2, rfl, Multiset.count_replicate_self 2 b⟩
          have hR : distinctMultSum q0 = b := by simp [distinctMultSum, hdms]
          have hrw : reducedWeight q0 = b := by simp [reducedWeight, hR]; omega
          exact ⟨by omega, h1, hrw, Or.inr (by rw [hR, show 2 * b - b = b by omega, hdms]; simp)⟩
      change S.card = 1; rw [hS_eq, Finset.card_singleton]
    rw [hEp0, e6, hEm1] at hgen; exact hgen
private lemma cX : (3 : ℝ) < π := by
  have h := Real.sin_lt (gG f0 (by norm_num : (0 : ℝ) < 6))
  rw [Real.sin_pi_div_six] at h; linarith
private lemma cY {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  have h0 : 0 ≤ 3 * (a + b) * (a - b) ^ 2 := d7 (by linarith) (ew _)
  have h1 : 4 * (a ^ 3 + b ^ 3) - (a + b) ^ 3 = 3 * (a + b) * (a - b) ^ 2 := by ring
  linarith
private lemma cZ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) :=
  (d4 (fu _) (gj.mpr ⟨by linarith, by linarith⟩) 3).trans (cY ha hb)
private lemma c3 : Tendsto saddleScale atTop (nhds 0) :=
  show Tendsto (fun n : ℕ => π / sqrt (6 * (n : ℝ))) atTop (nhds 0) from
    fo.div_atTop (tendsto_sqrt_atTop.comp
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6) en))
private lemma c4 : ∀ᶠ n in atTop, 0 < saddleScale n := by
  filter_upwards [d1 1] with n _
  exact gG f0 (fy.mpr (by positivity))
private lemma c5 {n : ℕ} (hn : 1 ≤ n) : π ^ 2 / (6 * saddleScale n ^ 2) = (n : ℝ) := by
  have hnp : 0 < (n : ℝ) := ec.mpr hn
  simp only [saddleScale, div_pow, fT (by positivity : 0 ≤ 6 * (n : ℝ))]; field_simp
private lemma c6 (p : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ p * exp (-(n : ℝ) * saddleScale n)) atTop (nhds 0) := by
  set c : ℝ := π / sqrt 6; have cpos : 0 < c := by positivity
  have hd := ((eF (2 * p)).comp (Tendsto.const_mul_atTop cpos
      (tendsto_sqrt_atTop.comp en))).const_mul (1 / c ^ (2 * p))
  rw [eJ] at hd; refine hd.congr' ?_
  filter_upwards [d1 1] with n hn
  have hnp : 0 < (n : ℝ) := ec.mpr hn
  simp only [Function.comp_apply, f3, gs (sqrt _), fT hnp.le, saddleScale,
    gQ (by norm_num : (0 : ℝ) ≤ 6)]
  have hc0 : c ^ (2 * p) ≠ 0 := gg _ cpos.ne'; have hn0 : sqrt (n : ℝ) ≠ 0 := (fy.mpr hnp).ne'
  have h60 : sqrt 6 ≠ 0 := (fy.mpr (by norm_num)).ne'
  have harg : -(c * sqrt (n : ℝ)) = -(n : ℝ) * (π / (sqrt 6 * sqrt (n : ℝ))) := by
    simp only [c]; field_simp; rw [fT hnp.le]
  rw [harg]; simp only [c] at hc0 ⊢; field_simp
private lemma c7 {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => saddleScale n ^ α) atTop (nhds 0) := by
  have h := (continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp c3
  rwa [zero_rpow hα.ne'] at h
private lemma c8 {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => saddleScale n ^ α * (-log (saddleScale n))) atTop (nhds 0) := by
  refine eb ?_ (by simpa using (c7 (gm hα)).const_mul (2 / α))
  filter_upwards [c4, c3.eventually (gt_mem_nhds gE)] with n hε hε1
  rw [ey (d7 (gU hε.le α) (neg_nonneg.mpr (log_nonpos hε.le hε1.le)))]
  have h1 := log_le_sub_one_of_pos (gv hε (-(α / 2))); rw [log_rpow hε] at h1
  have hm := dW (show -(α / 2) * log (saddleScale n) ≤
    saddleScale n ^ (-(α / 2)) by linarith) (by positivity : 0 ≤ 2 / α)
  rw [← ez, show (2 / α) * -(α / 2) = -1 by field_simp, neg_one_mul] at hm
  calc saddleScale n ^ α * (-log (saddleScale n))
      ≤ saddleScale n ^ α * ((2 / α) * saddleScale n ^ (-(α / 2))) := dW hm (gU hε.le α)
    _ = 2 / α * saddleScale n ^ (α / 2) := by
        rw [mul_left_comm, ← eZ hε, show α + -(α / 2) = α / 2 by ring]
private lemma c9 : exp (-1) ≤ 1 / 2 := by
  rw [gx, fg]; exact eD eV (by linarith [eg (1 : ℝ)])
private lemma da {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t / 2 ≤ 1 - exp (-t) := by
  have hm : MonotoneOn (fun s : ℝ => 1 - s + s ^ 2 / 2 - exp (-s)) (Set.Ici 0) :=
    eC (gB 0) (by fun_prop) (fun _ _ => by fun_prop) fun s _ => by
      have hd : HasDerivAt (fun w => 1 - w + w ^ 2 / 2 - exp (-w)) (-1 + s + exp (-s)) s := by
        have h0 := (((gL s (1 : ℝ)).sub (et s)).add ((eX 2 s).div_const 2)).sub ((f5 s).exp)
        exact h0.congr_deriv (by ring)
      rw [hd.deriv]; linarith [eg (-s)]
  have h0 := hm Set.self_mem_Ici ht0 ht0; simp at h0
  linarith [show t ^ 2 ≤ t by rw [sq]; exact eo ht0 ht1]
private lemma db {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : exp t ≤ 1 + t + t ^ 2 := by
  have hm : MonotoneOn (fun s : ℝ => (1 + s + s ^ 2) * exp (-s)) (Set.Icc 0 1) :=
    eC (convex_Icc 0 1) (by fun_prop) (fun _ _ => by fun_prop) fun s hs =>
      by
      rw [interior_Icc] at hs
      have hd : HasDerivAt (fun w => (1 + w + w ^ 2) * exp (-w)) (s * (1 - s) * exp (-s)) s := by
        exact ((((gL s (1 : ℝ)).add (et s)).add
          (eX 2 s)).mul ((f5 s).exp)).congr_deriv (by norm_num; ring)
      rw [hd.deriv]; exact d7 (d7 hs.1.le (by linarith [hs.2])) (d3 _).le
  have h0 : 1 ≤ (1 + t + t ^ 2) * exp (-t) := by
    simpa using hm ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  have hmul := dX h0 (d3 t).le; rwa [eY, ez, ← eP, fJ, fm, eO] at hmul
private lemma dc {u : ℝ} (hu : u < 1) (L : ℕ) :
    (range L).sum (fun j => u ^ j) = (1 - u ^ L) / (1 - u) := by
  rw [geom_sum_eq hu.ne]; have : u - 1 ≠ 0 := by linarith
  have : 1 - u ≠ 0 := by linarith
  field_simp; ring
private lemma dd (u : ℝ) (K : ℕ) :
    (1 - u) ^ 2 * (range (K + 1)).sum (fun m => (m : ℝ) * u ^ m) =
      u - u ^ (K + 1) * (((K + 1 : ℕ) : ℝ) * (1 - u) + u) ∧
    (1 - u) ^ 3 * (range (K + 1)).sum (fun m => (m : ℝ) ^ 2 * u ^ m) =
      u * (1 + u) - u ^ (K + 1) * (((K + 1 : ℕ) : ℝ) ^ 2 * (1 - u) ^ 2 +
        2 * ((K + 1 : ℕ) : ℝ) * u * (1 - u) + u * (1 + u)) ∧
    (1 - u) ^ 4 * (range (K + 1)).sum (fun m => (m : ℝ) ^ 3 * u ^ m) =
      u * (1 + 4 * u + u ^ 2) - u ^ (K + 1) * (((K + 1 : ℕ) : ℝ) ^ 3 * (1 - u) ^ 3 +
        3 * ((K + 1 : ℕ) : ℝ) ^ 2 * u * (1 - u) ^ 2 +
        3 * ((K + 1 : ℕ) : ℝ) * u * (1 + u) * (1 - u) +
        u * (1 + 4 * u + u ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · induction K with
    | zero => simp
    | succ t ih => rw [fY, gu, ih, pow_succ u (t + 1)]; push_cast; ring
  · induction K with
    | zero => simp; ring
    | succ t ih => rw [fY, gu, ih, pow_succ u (t + 1)]; push_cast; ring
  · induction K with
    | zero => simp; ring
    | succ t ih => rw [fY, gu, ih, pow_succ u (t + 1)]; push_cast; ring
private lemma df (I : Finset ℕ) (M t : ℕ) (pr : ℕ → ℕ → ℝ) (vl : ℕ → ℕ → ℕ) :
    (1 / (2 * π)) * (∫ θ in (-π)..Real.pi, Complex.exp (-(Complex.I * ((t : ℝ) * θ : ℂ))) *
      I.prod (fun k => (range (M + 1)).sum (fun m =>
        (pr k m : ℂ) * Complex.exp (Complex.I * ((vl k m : ℝ) * θ : ℂ))))).re =
    (Fintype.piFinset (fun _ : I => range (M + 1))).sum (fun g =>
      if I.attach.sum (fun k => vl k.1 (g k)) = t then I.attach.prod (fun k => pr k.1 (g k))
      else 0) := by
  set Ω : Finset (I → ℕ) := Fintype.piFinset (fun _ : I => range (M + 1))
  have hexp : ∀ θ : ℝ, I.prod (fun k => (range (M + 1)).sum (fun m =>
      (pr k m : ℂ) * Complex.exp (Complex.I * ((vl k m : ℝ) * θ : ℂ)))) =
      Ω.sum (fun g => ((I.attach.prod (fun k => pr k.1 (g k)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((I.attach.sum (fun k => vl k.1 (g k)) : ℕ) : ℝ) * θ : ℂ))) :=
    fun θ => by
      rw [← prod_attach I, prod_sum]; refine sum_bij (fun g _ k => g k (eG _ k))
        (fun g hg => ep.mpr fun k => mem_pi.mp hg k (eG _ k))
        (fun g1 _ g2 _ h => funext fun k => funext fun _ => congr_fun h k)
        (fun g hg => ⟨fun k _ => g k, mem_pi.mpr fun k _ => ep.mp hg k, funext fun _ => rfl⟩)
        fun g _ => by
          rw [prod_attach I.attach (fun x => (pr x.1 (g x (eG _ x)) : ℂ) *
            Complex.exp (Complex.I * (((vl x.1 (g x (eG _ x)) : ℕ) : ℝ) * θ : ℂ))),
            fX, Complex.ofReal_prod, ← Complex.exp_sum]
          congr 1; simp only [gz, Complex.ofReal_sum]; rw [gr, ed]
  have horth : ∀ d : ℤ, (∫ θ in (-π)..Real.pi, Complex.exp (Complex.I * ((d : ℝ) * θ : ℂ))) =
      if d = 0 then (2 * π : ℂ) else 0 := fun d => by
    by_cases hd : d = 0
    · subst hd; simp [integral_const]; ring
    · have hne : Complex.I * (d : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hd)
      have hF : ∀ θ ∈ Set.uIcc (-π) π, HasDerivAt
          (fun s : ℝ => Complex.exp (Complex.I * ((d : ℝ) * s : ℂ)) / (Complex.I * (d : ℂ)))
          (Complex.exp (Complex.I * ((d : ℝ) * θ : ℂ))) θ := fun θ _ =>
        ((((Complex.ofRealCLM.hasDerivAt.const_mul (d : ℂ)).const_mul
          Complex.I).congr_of_eventuallyEq
          (ff fun _ => by simp)).cexp.div_const _).congr_deriv
          (by simp [mul_div_cancel_right₀ _ hne])
      rw [if_neg hd, gi hF (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hp : Complex.exp (Complex.I * ((d : ℝ) * π : ℂ)) =
          Complex.exp (Complex.I * ((d : ℝ) * (-π : ℝ) : ℂ)) :=
        Complex.exp_eq_exp_iff_exists_int.mpr ⟨d, by push_cast; ring⟩
      rw [hp, sub_self]
  have hint : (∫ θ in (-π)..Real.pi, Complex.exp (-(Complex.I * ((t : ℝ) * θ : ℂ))) *
      I.prod (fun k => (range (M + 1)).sum (fun m =>
        (pr k m : ℂ) * Complex.exp (Complex.I * ((vl k m : ℝ) * θ : ℂ))))) =
      (2 * π : ℂ) * (Ω.sum (fun g => if I.attach.sum (fun k => vl k.1 (g k)) = t
        then I.attach.prod (fun k => pr k.1 (g k)) else 0) : ℝ) := by
    simp_rw [hexp, ed]
    rw [intervalIntegral.integral_finsetSum fun _ _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    rw [d5 rfl fun g (_ : g ∈ Ω) => show _ = ((I.attach.prod (fun k => pr k.1 (g k)) : ℝ) : ℂ) *
          if ((I.attach.sum (fun k => vl k.1 (g k)) : ℕ) : ℤ) - t = 0 then (2 *
            π : ℂ) else 0 by
      rw [← horth, ← fW]; refine gK fun θ _ => ?_
      rw [← ez, e9 (Complex.exp _), ez, ← Complex.exp_add]; congr 2; push_cast; ring,
      Complex.ofReal_sum, ed]
    refine d5 rfl fun g _ => ?_
    by_cases he : I.attach.sum (fun k => vl k.1 (g k)) = t
    · simp [he, mul_comm]
    · have hne : (((I.attach.sum (fun k => vl k.1 (g k)) : ℕ) : ℤ) - t) ≠ 0 := by omega
      rw [if_neg hne, if_neg he]; simp
  rw [hint, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
    Complex.ofReal_re, ← ez, one_div_mul_cancel (by positivity : 2 * π ≠ 0), eY]
private lemma dh {n : ℕ} (hn : 1 ≤ n) (hε : 0 < saddleScale n)
    (hεlt : saddleScale n < 1 / 256) :
    let K := Nat.floor (1 / saddleScale n) + 1
    4 ≤ K ∧ 20 * K ≤ n ∧ ∀ k ∈ Icc (2 * K) (20 * K),
      2 ≤ (k : ℝ) * saddleScale n ∧ (k : ℝ) * saddleScale n ≤ 21 := by
  set ε := saddleScale n; set K := Nat.floor (1 / ε) + 1
  have h3 : 3 ≤ Nat.floor (1 / ε) := fG ((eH hε).mpr (by norm_num; linarith))
  have hK4 : 4 ≤ K := by omega
  have h20K : 20 * K ≤ n := by
    suffices 20 * (K : ℝ) ≤ (n : ℝ) by exact_mod_cast this
    have h1d : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr (by linarith)
    have hf : (K : ℝ) ≤ 2 / ε := by
      have hfl := fA (show 0 ≤ 1 / ε by positivity)
      have hKr : (K : ℝ) = (Nat.floor (1 / ε) : ℝ) + 1 := by simp [K]
      linarith [show 1 / ε + 1 / ε = 2 / ε by ring]
    rw [← c5 hn]; refine dY (by linarith [show 20 * (2 / ε) = 40 / ε by ring] :
      20 * (K : ℝ) ≤ 40 / ε) ?_
    rw [eI hε (by positivity)]
    have hp2 : (9 : ℝ) ≤ π ^ 2 := by nlinarith [cX]
    nlinarith
  refine ⟨hK4, h20K, fun k hk => ⟨?_, ?_⟩⟩
  · have h1 : 1 / ε < (K : ℝ) := by simp only [K]; push_cast; exact eN _
    have h2 : 2 * (1 / ε) ≤ (k : ℝ) := by
      linarith [show 2 * (K : ℝ) ≤ (k : ℝ) by exact_mod_cast (d2.mp hk).1]
    have := dX h2 hε.le; rwa [ez, one_div_mul_cancel hε.ne', eO] at this
  · have h1 : (K : ℝ) * ε ≤ 1 + ε := by
      simp only [K]; push_cast; rw [add_mul, eY]
      linarith [(eH hε).mp (fA (show 0 ≤ 1 / ε by positivity))]
    linarith [dX (show (k : ℝ) ≤ 20 * (K : ℝ) by exact_mod_cast (d2.mp hk).2) hε.le]
private lemma di {ε : ℝ} (hε : 0 < ε) (k : ℕ) (hk : 1 ≤ k) :
    let q := exp (-ε)
    (k : ℝ) * q ^ k / (1 - q ^ k) ≤ 1 / ε ∧
    (k : ℝ) ^ 2 * q ^ k / (1 - q ^ k) ^ 2 ≤ 1 / ε ^ 2 := by
  intro q; have hkp : 0 < (k : ℝ) := ec.mpr hk; have hq0 : 0 < q := d3 _
  have hqk : 0 < 1 - q ^ k := by linarith [ex hq0.le (d9.mpr (by linarith)) (show k ≠ 0 by omega)]
  refine ⟨?_, ?_⟩
  · have hd : 0 < exp ((k : ℝ) * ε) - 1 := eK.mpr (one_lt_exp_iff.mpr (fr hkp hε))
    have he : q ^ k / (1 - q ^ k) = 1 / (exp ((k : ℝ) * ε) - 1) := by
      have hqk_eq : q ^ k = exp (-((k : ℝ) * ε)) := by simp only [q, ← ea, mul_neg]
      rw [div_eq_div_iff hqk.ne' hd.ne', hqk_eq, eY, go, eO, ← eP, fJ, fm]
    rw [gA, he, mul_one_div, eI hd hε, eY]; linarith [eg ((k : ℝ) * ε)]
  · rw [eI (by positivity) (by positivity), eY]
    have hm := dX (d4 (by positivity) (aP (show 0 ≤ (k : ℝ) * ε / 2 by positivity)) 2) (fU hq0 k).le
    have h1 : q ^ k = exp (-((k : ℝ) * ε / 2)) ^ 2 := by
      rw [← ea, ← ea]; congr 1; push_cast; ring
    have h2 : exp ((k : ℝ) * ε / 2) * exp (-((k : ℝ) * ε / 2)) = 1 := by
      rw [← eP, f6, fm]
    have hid : (exp ((k : ℝ) * ε / 2) - exp (-((k : ℝ) * ε / 2))) ^ 2 * q ^ k =
        (1 - q ^ k) ^ 2 := by
      rw [h1, ← f3, sub_mul, h2, ← sq, ← h1]
    rw [hid] at hm
    linarith [show (2 * ((k : ℝ) * ε / 2)) ^ 2 * q ^ k = (k : ℝ) ^ 2 * q ^ k * ε ^ 2 by ring]
private lemma dk {n k : ℕ} (hn : 100 ≤ n) (hε : 0 < saddleScale n)
    (hεlt : saddleScale n < 1 / 256) (hk : k ∈ Icc 1 n) :
    let ε := saddleScale n; let q := exp (-ε); let u := q ^ k
    let T := (1 - u ^ (n + 1)) / (1 - u)
    let pr : ℕ → ℝ := fun m => T⁻¹ * u ^ m
    let μ := (range (n + 1)).sum (fun m => pr m * ((k * m : ℕ) : ℝ))
    let σ2 := (range (n + 1)).sum (fun m => pr m * (((k * m : ℕ) : ℝ) - μ) ^ 2)
    let τ := (range (n + 1)).sum (fun m => pr m * |((k * m : ℕ) : ℝ) - μ| ^ 3)
    |μ - (k : ℝ) * u / (1 - u)| ≤ 16 * (n : ℝ) ^ 3 * exp (-(n : ℝ) * ε) ∧
    |σ2 - (k : ℝ) ^ 2 * u / (1 - u) ^ 2| ≤ 128 * (n : ℝ) ^ 5 * exp (-(n : ℝ) * ε) ∧
    τ ≤ 64 * ((k : ℝ) ^ 3 * u * (1 + u) / (1 - u) ^ 3) := by
  rcases d2.mp hk with ⟨hk1, hkn⟩; intro ε q u T pr μ σ2 τ
  have hq0 : 0 < q := d3 _; have hq1 : q < 1 := d9.mpr (by linarith)
  have hu0 : 0 < u := fU hq0 k; have hu1 : u < 1 := ex hq0.le hq1 (show k ≠ 0 by omega)
  have h1u : 0 < 1 - u := by linarith
  have he_inv : 1 / ε ≤ (n : ℝ) := (fd hε).mpr (by
    rw [← c5 (by omega), div_mul_eq_mul_div, one_le_div (by positivity)]
    linarith [dX (d4 (by norm_num) cX.le 2) hε.le, dX (show 6 * ε ≤ 9 by linarith) hε.le])
  have h1u_i : 1 / (1 - u) ≤ 2 * (n : ℝ) := by
    have : ε / 2 ≤ 1 - u := dY (da hε.le (by linarith)) (by linarith [eh hq0.le hq1.le hk1])
    linarith [eD (gm hε) this, show 1 / (ε / 2) = 2 * (1 / ε) by ring]
  set E := exp (-(n : ℝ) * ε); have huN : u ^ (n + 1) ≤ E := by
    simp only [u, q, ← ea, E]; refine ei.mpr ?_
    have : n ≤ k * (n + 1) := dY (by omega) (Nat.le_mul_of_pos_left _ hk1)
    have hkr : (n : ℝ) ≤ ((k * (n + 1) : ℕ) : ℝ) := eA.mpr this; push_cast at hkr ⊢; nlinarith
  have huN_half : 1 / 2 ≤ 1 - u ^ (n + 1) := by
    have : E ≤ exp (-1) := ei.mpr (by linarith [(fd hε).mp he_inv])
    linarith [c9]
  have hTp : 0 < T := gG (by linarith) h1u
  have hps : (range (n + 1)).sum pr = 1 := by
    simp only [pr, ← ed, dc hu1 (n + 1)]; exact inv_mul_cancel₀ hTp.ne'
  rcases dd u n with ⟨hg1, hg2, hg3⟩; have hkn_r : (k : ℝ) ≤ (n : ℝ) := eA.mpr hkn
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hmd : μ - (k : ℝ) * u / (1 - u) =
      -((k : ℝ) * ((n + 1 : ℕ) : ℝ) * u ^ (n + 1) / (1 - u ^ (n + 1))) := by
    have hμ : μ = T⁻¹ * (k : ℝ) * (range (n + 1)).sum (fun m => (m : ℝ) * u ^ m) := by
      simp only [μ, pr, ed]; exact d5 rfl fun m _ => by push_cast; ring
    rw [hμ]; simp only [T, inv_div]; have : 1 - u ^ (n + 1) ≠ 0 := by linarith
    have : 1 - u ≠ 0 := h1u.ne'
    field_simp; linarith [congr_arg ((k : ℝ) * ·) hg1]
  have hmb : |μ - (k : ℝ) * u / (1 - u)| ≤ 16 * (n : ℝ) ^ 3 * E := by
    rw [hmd, gy, d6 (by positivity)]
    have h1 : (k : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
      calc _ ≤ (n : ℝ) * (2 * (n : ℝ)) :=
            em hkn_r (by push_cast; linarith) (by positivity) (by positivity)
        _ = 2 * (n : ℝ) ^ 2 := by ring
    have h2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      simpa [pow_succ] using dW hn1_r (ew (n : ℝ))
    calc _ ≤ (2 * (n : ℝ) ^ 2) * E / (1 / 2) :=
          fE (by positivity) (em h1 huN (by positivity) (by positivity)) (by
            norm_num) huN_half
      _ ≤ 16 * (n : ℝ) ^ 3 * E := by have hE0 : 0 ≤ E := (d3 _).le; nlinarith
  have hσ_id : σ2 = T⁻¹ * (k : ℝ) ^ 2 * (range (n + 1)).sum (fun m => (m : ℝ) ^ 2 * u ^ m) -
    μ ^ 2 := by
    have h1 : ∀ m, pr m * (((k * m : ℕ) : ℝ) - μ) ^ 2 =
        T⁻¹ * (k : ℝ) ^ 2 * ((m : ℝ) ^ 2 * u ^ m) - 2 * μ * (pr m * ((k * m : ℕ) : ℝ)) + μ ^ 2 *
          pr m :=
      fun _ => by simp only [pr]; push_cast; ring
    simp only [σ2, h1, el, eu, ← ed, hps]; change _ - 2 * μ * μ + μ ^ 2 * 1 = _; ring
  have hvb : |σ2 - (k : ℝ) ^ 2 * u / (1 - u) ^ 2| ≤ 128 * (n : ℝ) ^ 5 * E := by
    have he2 : T⁻¹ * (k : ℝ) ^ 2 * (range (n + 1)).sum (fun m => (m : ℝ) ^ 2 * u ^ m) -
        (k : ℝ) ^ 2 * u * (1 + u) / (1 - u) ^ 2 =
        -((k : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) * u ^ (n + 1) *
          (((n + 1 : ℕ) : ℝ) * (1 - u) + 2 * u) * (1 / (1 - u)) / (1 - u ^ (n + 1))) := by
      have hne1 : 1 - u ^ (n + 1) ≠ 0 := by linarith
      have hne2 : 1 - u ≠ 0 := h1u.ne'
      have hsr : (range (n + 1)).sum (fun m => (m : ℝ) ^ 2 * u ^ m) =
          (u * (1 + u) - u ^ (n + 1) * (((n + 1 : ℕ) : ℝ) ^ 2 * (1 - u) ^ 2 +
            2 * ((n + 1 : ℕ) : ℝ) * u * (1 - u) + u * (1 + u))) / (1 - u) ^ 3 :=
        (eq_div_iff (gg 3 hne2)).mpr (by rw [e9]; exact hg2)
      simp only [T, inv_div, hsr]; field_simp; ring
    have he2_bd : |T⁻¹ * (k : ℝ) ^ 2 * (range (n + 1)).sum (fun m => (m : ℝ) ^ 2 * u ^ m) -
        (k : ℝ) ^ 2 * u * (1 + u) / (1 - u) ^ 2| ≤ 64 * (n : ℝ) ^ 5 * E := by
      rw [he2, gy, d6 (by positivity)]
      have ha : (k : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by
        calc _ ≤ (n : ℝ) ^ 2 * (2 * (n : ℝ)) :=
              em (d4 (by positivity) hkn_r 2)
              (by push_cast; linarith) (by positivity) (by positivity)
          _ = 2 * (n : ℝ) ^ 3 := by ring
      have hb : ((n + 1 : ℕ) : ℝ) * (1 - u) + 2 * u ≤ 4 * (n : ℝ) := by
        linarith [eo (ef (n + 1)) (by linarith : 1 - u ≤ 1),
          show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      calc _ ≤ (2 * (n : ℝ) ^ 3) * E * (4 * (n : ℝ)) * (2 * (n : ℝ)) / (1 / 2) :=
            fE (by positivity) (em (em (em ha huN
              (by positivity) (by positivity)) hb (by positivity) (by positivity)) h1u_i
              (by positivity) (by positivity)) (by norm_num) huN_half
        _ ≤ 64 * (n : ℝ) ^ 5 * E := by
            linarith [show 0 ≤ (n : ℝ) ^ 5 * E by positivity,
              show (2 * (n : ℝ) ^ 3) * E * (4 * (n : ℝ)) * (2 * (n : ℝ)) / (1 / 2) = 32 *
                (n : ℝ) ^ 5 * E by ring]
    have hμ_le : μ ≤ (k : ℝ) * u / (1 - u) := by
      have : 0 ≤ (k : ℝ) * ((n + 1 : ℕ) : ℝ) * u ^ (n + 1) / (1 - u ^ (n + 1)) := by positivity
      linarith [hmd]
    have hμ_nn : 0 ≤ μ := es fun _ _ => by simp only [pr]; positivity
    have hmg : (k : ℝ) * u / (1 - u) ≤ (n : ℝ) := dY (di hε k hk1).1 he_inv
    have hsq_bd : |μ ^ 2 - ((k : ℝ) * u / (1 - u)) ^ 2| ≤ 64 * (n : ℝ) ^ 5 * E := by
      rw [show μ ^ 2 - ((k : ℝ) * u / (1 - u)) ^ 2 =
        (μ - (k : ℝ) * u / (1 - u)) * (μ + (k : ℝ) * u / (1 - u)) by ring,
        fs, d6 (add_nonneg hμ_nn (by positivity))]
      have h45 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
        simpa [pow_succ] using dW hn1_r (by positivity : 0 ≤ (n : ℝ) ^ 4)
      have h1 : |μ - (k : ℝ) * u / (1 - u)| * (μ + (k : ℝ) * u / (1 - u)) ≤ 32 * (n : ℝ) ^ 4 * E :=
        by
        calc _ ≤ (16 * (n : ℝ) ^ 3 * E) * (2 * (n : ℝ)) :=
              em hmb (by linarith) (by positivity) (by positivity)
          _ = 32 * (n : ℝ) ^ 4 * E := by ring
      refine h1.trans ?_
      calc 32 * (n : ℝ) ^ 4 * E ≤ 64 * (n : ℝ) ^ 4 * E :=
            dX (dX (by norm_num) (by positivity))
              (d3 _).le
        _ ≤ 64 * (n : ℝ) ^ 5 * E :=
            dX (dW h45 (by norm_num)) (d3 _).le
    have hid : σ2 - (k : ℝ) ^ 2 * u / (1 - u) ^ 2 =
        (T⁻¹ * (k : ℝ) ^ 2 * (range (n + 1)).sum (fun m => (m : ℝ) ^ 2 * u ^ m) -
          (k : ℝ) ^ 2 * u * (1 + u) / (1 - u) ^ 2) - (μ ^ 2 - ((k : ℝ) * u / (1 - u)) ^ 2) := by
      have h0 : (k : ℝ) ^ 2 * u * (1 + u) / (1 - u) ^ 2 - ((k : ℝ) * u / (1 - u)) ^ 2 =
          (k : ℝ) ^ 2 * u / (1 - u) ^ 2 := by have : 1 - u ≠ 0 := h1u.ne'; field_simp; ring
      rw [hσ_id, ← h0]; ring
    rw [hid]; refine (abs_sub _ _).trans ?_
    calc _ ≤ 64 * (n : ℝ) ^ 5 * E + 64 * (n : ℝ) ^ 5 * E := eM he2_bd hsq_bd
      _ = 128 * (n : ℝ) ^ 5 * E := by ring
  refine ⟨hmb, hvb, ?_⟩
  set τg := (k : ℝ) ^ 3 * u * (1 + u) / (1 - u) ^ 3
  have he3 : (range (n + 1)).sum (fun m => pr m * ((k * m : ℕ) : ℝ) ^ 3) ≤ 12 * τg := by
    have h1 : (range (n + 1)).sum (fun m => (m : ℝ) ^ 3 * u ^ m) ≤ 6 * u * (1 + u) / (1 - u) ^ 4 :=
      by
      rw [eH (by positivity), e9, hg3]
      have : 0 ≤ u ^ (n + 1) * (((n + 1 : ℕ) : ℝ) ^ 3 * (1 - u) ^ 3 +
        3 * ((n + 1 : ℕ) : ℝ) ^ 2 * u * (1 - u) ^ 2 +
        3 * ((n + 1 : ℕ) : ℝ) * u * (1 + u) * (1 - u) +
        u * (1 + 4 * u + u ^ 2)) := by positivity
      linarith [dW (show 1 + 4 * u + u ^ 2 ≤ 6 * (1 + u) by
        linarith [eB hu0.le hu1.le (n := 2)]) hu0.le]
    have hTinv : T⁻¹ ≤ 2 * (1 - u) := by
      simp only [T, inv_div]
      calc (1 - u) / (1 - u ^ (n + 1)) ≤ (1 - u) / (1 / 2) :=
            fQ h1u.le (by norm_num) huN_half
        _ = 2 * (1 - u) := by ring
    rw [show (range (n + 1)).sum (fun m => pr m * ((k * m : ℕ) : ℝ) ^ 3) =
      T⁻¹ * (k : ℝ) ^ 3 * (range (n + 1)).sum (fun m => (m : ℝ) ^ 3 * u ^ m) by
        simp only [pr, ed]; exact d5 rfl fun _ _ => by push_cast; ring]
    calc T⁻¹ * (k : ℝ) ^ 3 * (range (n + 1)).sum (fun m => (m : ℝ) ^ 3 * u ^ m)
        ≤ (2 * (1 - u)) * (k : ℝ) ^ 3 * (6 * u * (1 + u) / (1 - u) ^ 4) :=
          em (dX hTinv (by positivity)) h1 (es fun _ _ => by positivity) (by positivity)
      _ = 12 * τg := by simp only [τg]; field_simp; ring
  have hμ_nn : 0 ≤ μ := es fun _ _ => by simp only [pr]; positivity
  have hμ3 : μ ^ 3 ≤ τg := by
    have hle : μ ≤ (k : ℝ) * u / (1 - u) := by
      linarith [hmd, show 0 ≤ (k : ℝ) * ((n + 1 : ℕ) : ℝ) * u ^ (n + 1) / (1 - u ^ (n +
        1)) by positivity]
    refine dY (d4 hμ_nn hle 3) ?_
    simp only [τg, div_pow, f3]; refine d0 ?_ (by positivity)
    have hu3 : u ^ 3 ≤ u * (1 + u) :=
      (eh hu0.le hu1.le (by omega : 2 ≤ 3)).trans
        (by rw [gu, eO, ← sq]; exact le_add_of_nonneg_left hu0.le)
    rw [ez]; exact dW hu3 (eL (ef k) 3)
  calc τ ≤ (range (n + 1)).sum (fun m => pr m * (4 * (((k * m : ℕ) : ℝ) ^ 3 + μ ^ 3))) :=
        ee fun m _ => dW
          (cZ (ef _) hμ_nn) (by simp only [pr]; positivity)
    _ = 4 * (range (n + 1)).sum (fun m => pr m * ((k * m : ℕ) : ℝ) ^ 3) + 4 * μ ^ 3 := by
        simp_rw [gu, el, ← gr, hps, ed]
        congr 1; · exact d5 rfl fun _ _ => by ring
        · ring
    _ ≤ 64 * τg := by linarith [show 0 ≤ τg by positivity]

/-- Elementary, modular-form-free and Tauberian-free proof of the Hardy-Ramanujan partition
asymptotic `p(n) ~ exp(pi * sqrt(2 * n / 3)) / (4 * n * sqrt(3))`, together with the explicit
all-`n` upper bound `p(n) <= exp(pi * sqrt(2 * n / 3))`. -/
theorem hardy_ramanujan_partition_asymptotic :
    (∀ n : ℕ, (partitionCount n : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))) ∧
      Filter.Tendsto (fun n : ℕ => (partitionCount n : ℝ) / hardyRamanujanAsymptotic n)
        Filter.atTop (nhds 1) := by
  refine ⟨aZ, ?_⟩
  let Tnk : ℕ → ℕ → ℝ := fun n k =>
    (1 - exp (-saddleScale n) ^ (k * (n + 1))) / (1 - exp (-saddleScale n) ^ k)
  let prob : ℕ → ℕ → ℕ → ℝ := fun n k m => (Tnk n k)⁻¹ * exp (-saddleScale n) ^ (k * m)
  let val : ℕ → ℕ → ℕ → ℕ := fun _ k m => k * m
  have hTp : ∀ᶠ n in atTop, ∀ k ∈ Icc 1 n,
      0 < Tnk n k ∧ (range (n + 1)).sum (fun m => prob n k m) = 1 := by
    filter_upwards [c4] with n hε k hk
    have hq1 : exp (-saddleScale n) < 1 := d9.mpr (by linarith)
    have hu1 : exp (-saddleScale n) ^ k < 1 := ex (d3 _).le hq1 (by have := (d2.mp hk).1; omega)
    have hp : 0 < Tnk n k := gG (eK.mpr (ex (d3 _).le hq1
        (Nat.mul_ne_zero (by have := (d2.mp hk).1; omega) (Nat.succ_ne_zero n))))
      (by linarith)
    refine ⟨hp, ?_⟩
    simp only [prob, ← ed]; simp_rw [gs]; rw [dc hu1 (n + 1), ← gs]; exact inv_mul_cancel₀ hp.ne'
  have hpm_ev : ∀ᶠ n : ℕ in atTop, 2 ≤ (n : ℝ) * saddleScale n := by
    filter_upwards [d1 10, c4,
      c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hε hεlt
    rw [show (n : ℝ) * saddleScale n = π ^ 2 / (6 * saddleScale n) by
      rw [← c5 (by omega)]; field_simp, eH (by positivity)]
    linarith [d4 (by norm_num) cX.le 2]
  have hvar : Tendsto (fun n : ℕ => saddleScale n ^ 3 * (Icc 1 n).sum (fun k =>
      let μ := (range (n + 1)).sum (fun m => prob n k m * (val n k m : ℝ))
      (range (n + 1)).sum (fun m => prob n k m * ((val n k m : ℝ) - μ) ^ 2)))
      atTop (nhds (π ^ 2 / 3)) := by
    rw [← gb]
    refine eb ?_ (by
      simpa only [e6, eJ, ← neg_mul] using (c3.const_mul 2).add ((c6 6).const_mul 176))
    filter_upwards [d1 100, c4,
      c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256)), hpm_ev] with n hn hε hεlt hKε
    set ε := saddleScale n; set q := exp (-ε)
    have hfac : ∀ x : ℝ, ε ^ 3 * x - π ^ 2 / 3 = ε ^ 3 * (x - π ^ 2 / (3 * ε ^ 3)) :=
      fun _ => by field_simp
    rw [fl, hfac, fs, eR (by positivity)]
    have hd1 : |(Icc 1 n).sum (fun k =>
        let μ := (range (n + 1)).sum (fun m => prob n k m * (val n k m : ℝ))
        (range (n + 1)).sum (fun m => prob n k m * ((val n k m : ℝ) - μ) ^ 2)) -
        (Icc 1 n).sum (fun k => (k : ℝ) ^ 2 * q ^ k / (1 - q ^ k) ^ 2)| ≤
        128 * (n : ℝ) ^ 6 * exp (-(n : ℝ) * ε) := by
      rw [← eu]; refine dY (fK _ _) ?_
      calc _ ≤ (Icc 1 n).sum (fun _ => 128 * (n : ℝ) ^ 5 * exp (-(n : ℝ) * ε)) :=
            ee fun k hk => by
              simpa [prob, Tnk, val, pow_mul] using (dk hn hε hεlt hk).2.1
        _ = 128 * (n : ℝ) ^ 6 * exp (-(n : ℝ) * ε) := by
            rw [fH, fP, show n + 1 - 1 = n by omega, fi]; ring
    have hd2 := (bH hε (by linarith) n hKε).2.1
    rw [← neg_mul] at hd2; have hn2 : ((n : ℝ) * ε) ^ 2 + 2 ≤ 3 * (n : ℝ) ^ 6 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have h1 : ((n : ℝ) * ε) ^ 2 ≤ (n : ℝ) ^ 2 :=
        d4 (by positivity) (eo (by positivity) (by linarith)) 2
      have h2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 6 := by
        simpa using pow_le_pow_right₀ hn1 (by omega : 2 ≤ 6)
      linarith [show (1 : ℝ) ≤ (n : ℝ) ^ 6 from one_le_pow₀ hn1]
    have hε3 : ε ^ 3 ≤ 1 := eB hε.le (by linarith)
    have htrv : |(Icc 1 n).sum (fun k =>
          let μ := (range (n + 1)).sum (fun m => prob n k m * (val n k m : ℝ))
          (range (n + 1)).sum (fun m => prob n k m * ((val n k m : ℝ) - μ) ^ 2)) -
        π ^ 2 / (3 * ε ^ 3)| ≤
        128 * (n : ℝ) ^ 6 * exp (-(n : ℝ) * ε) +
        (2 / ε ^ 2 + 16 / ε ^ 3 * (((n : ℝ) * ε) ^ 2 + 2) * exp (-(n : ℝ) * ε)) := by
      dsimp only [q] at hd1 ⊢; rw [gj] at hd1 hd2 ⊢; constructor <;> linarith
    have hm1 := dW htrv (show 0 ≤ ε ^ 3 by positivity)
    rw [show ε ^ 3 * (128 * (n : ℝ) ^ 6 * exp (-(n : ℝ) * ε) +
        (2 / ε ^ 2 + 16 / ε ^ 3 * (((n : ℝ) * ε) ^ 2 + 2) * exp (-(n : ℝ) * ε))) =
        ε ^ 3 * (128 * (n : ℝ) ^ 6 * exp (-(n : ℝ) * ε)) +
        2 * ε + 16 * (((n : ℝ) * ε) ^ 2 + 2) * exp (-(n : ℝ) * ε) by field_simp; ring] at hm1
    exact hm1.trans (by
      have ha1 := dX hε3 (show 0 ≤ 128 * (n : ℝ) ^ 6 * exp (-(n : ℝ) * ε) by positivity)
      have ha2 := dX hn2 (d3 (-(n : ℝ) * ε)).le
      dsimp only [ε] at ha1 ha2 ⊢; linarith)
  have hmean : Tendsto (fun n : ℕ => saddleScale n ^ (13 / 10 : ℝ) *
      |(n : ℝ) - (Icc 1 n).sum (fun k =>
        (range (n + 1)).sum (fun m => prob n k m * (val n k m : ℝ)))|) atTop (nhds 0) := by
    refine eb ?_ (by
      simpa only [e6, eJ, ← neg_mul] using
        ((c7 (by norm_num : (0 : ℝ) < 3 / 10)).const_mul 2).add ((c6 4).const_mul 32))
    filter_upwards [d1 100, c4,
      c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256)), hpm_ev] with n hn hε hεlt hKε
    set ε := saddleScale n; set q := exp (-ε); rw [ey (by positivity)]
    have hd1 : |(Icc 1 n).sum (fun k => (range (n + 1)).sum (fun m => prob n k m *
      (val n k m : ℝ))) -
        (Icc 1 n).sum (fun k => (k : ℝ) * q ^ k / (1 - q ^ k))| ≤ 16 * (n : ℝ) ^ 4 *
          exp (-(n : ℝ) * ε) := by
      rw [← eu]; refine dY (fK _ _) ?_
      calc _ ≤ (Icc 1 n).sum (fun _ => 16 * (n : ℝ) ^ 3 * exp (-(n : ℝ) * ε)) :=
            ee fun k hk => by simpa [prob, Tnk, val,
              pow_mul] using (dk hn hε hεlt hk).1
        _ = 16 * (n : ℝ) ^ 4 * exp (-(n : ℝ) * ε) := by
            rw [fH, fP, show n + 1 - 1 = n by omega, fi]; ring
    have hd2 := (bH hε (by linarith) n hKε).1
    rw [c5 (by omega)] at hd2; rw [f7]
    have htri : |(Icc 1 n).sum (fun k => (range (n + 1)).sum (fun m => prob n k m *
      (val n k m : ℝ))) - (n : ℝ)| ≤ 2 / ε + 16 * (n : ℝ) ^ 4 * exp (-(n : ℝ) * ε) +
        8 / ε ^ 2 * ((n : ℝ) * ε + 1) * exp (-(n : ℝ) * ε) := by
      dsimp only [q] at hd1 ⊢; rw [← neg_mul] at hd2; rw [gj] at hd1 hd2 ⊢; constructor <;> linarith
    have ha : ε ^ (13 / 10 : ℝ) * (2 / ε) = 2 * ε ^ (3 / 10 : ℝ) := by
      rw [mul_div_assoc', e9 _ (2 : ℝ), gA, gX, ← gw ε, ← eZ hε]; norm_num
    have hb : ε ^ (13 / 10 : ℝ) ≤ 1 := rpow_le_one hε.le (by linarith) (by norm_num)
    have hc : ε ^ (13 / 10 : ℝ) * (8 / ε ^ 2) * ((n : ℝ) * ε + 1) ≤ 16 * (n : ℝ) ^ 4 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have h1 : ε ^ (13 / 10 : ℝ) / ε ^ 2 ≤ (n : ℝ) := by
        rw [gX, show (ε ^ 2)⁻¹ = ε ^ (-(2 : ℝ)) by rw [gd hε.le]; norm_cast, ← eZ hε]
        refine dY (fc hε (by linarith) (by norm_num : -(1 : ℝ) ≤ 13 / 10 + -2)) ?_
        rw [gw, fg]; exact (fd hε).mpr (by linarith)
      have h2 : (n : ℝ) * ε + 1 ≤ 2 * (n : ℝ) := by linarith [eo (ef n) (by linarith : ε ≤ 1)]
      have h3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by omega)
      calc _ = 8 * (ε ^ (13 / 10 : ℝ) / ε ^ 2) * ((n : ℝ) * ε + 1) := by ring
        _ ≤ 8 * (n : ℝ) * (2 * (n : ℝ)) :=
            em (by linarith) h2 (by positivity) (by positivity)
        _ ≤ 16 * (n : ℝ) ^ 4 := by linarith
    calc _ ≤ ε ^ (13 / 10 : ℝ) * (2 / ε) + ε ^ (13 / 10 : ℝ) * (16 * (n : ℝ) ^ 4 * exp (-(n : ℝ) *
      ε)) +
            ε ^ (13 / 10 : ℝ) * (8 / ε ^ 2) * ((n : ℝ) * ε + 1) * exp (-(n : ℝ) * ε) := by
          linarith [dW htri (gU hε.le (13 / 10))]
      _ ≤ 2 * ε ^ (3 / 10 : ℝ) + 32 * ((n : ℝ) ^ 4 * exp (-(n : ℝ) * ε)) := by
          rw [ha]; linarith [e4 (by positivity : 0 ≤ 16 * (n : ℝ) ^ 4 * exp (-(n : ℝ) * ε)) hb,
            dX hc (d3 (-(n : ℝ) * ε)).le]
  have hthird : Tendsto (fun n : ℕ => saddleScale n ^ (41 / 10 : ℝ) * (Icc 1 n).sum (fun k =>
      let μ := (range (n + 1)).sum (fun m => prob n k m * (val n k m : ℝ))
      (range (n + 1)).sum (fun m => prob n k m * |(val n k m : ℝ) - μ| ^ 3))) atTop (nhds 0) := by
    refine eb ?_
      (by simpa only [eJ] using (c7 (by norm_num : (0 : ℝ) < 1 / 10)).const_mul 64000)
    filter_upwards [d1 100, c4,
      c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256)), hpm_ev] with n hn hε hεlt hKε
    set ε := saddleScale n; set q := exp (-ε); have hpnn : ∀ k m, 0 ≤ prob n k m := fun k m => by
      have hqle : exp (-saddleScale n) ≤ 1 := e5.mpr (by linarith)
      exact d7 (inv_nonneg.mpr (fh (eE.mpr (eB (d3 _).le hqle))
        (eE.mpr (eB (d3 _).le hqle)))) (eL (d3 _).le _)
    rw [ey (d7 (gU hε.le _) (es fun k _ => es fun m _ => d7 (hpnn k m) (by positivity)))]
    have hs : (Icc 1 n).sum (fun k =>
        let μ := (range (n + 1)).sum (fun m => prob n k m * (val n k m : ℝ))
        (range (n + 1)).sum (fun m => prob n k m * |(val n k m : ℝ) - μ| ^ 3)) ≤ 64000 / ε ^ 4 := by
      calc _ ≤ (Icc 1 n).sum (fun k => 64 * ((k : ℝ) ^ 3 * q ^ k * (1 + q ^ k) / (1 -
        q ^ k) ^ 3)) :=
            ee fun k hk => by simpa [prob, Tnk, val, pow_mul] using (dk hn hε hεlt hk).2.2
        _ ≤ 64000 / ε ^ 4 := by
            rw [← ed]; linarith [(bH hε (by linarith) n hKε).2.2,
              show 64 * (1000 / ε ^ 4) = 64000 / ε ^ 4 by ring]
    calc _ ≤ ε ^ (41 / 10 : ℝ) * (64000 / ε ^ 4) := dW hs (by positivity)
      _ = 64000 * ε ^ (1 / 10 : ℝ) := by
          rw [mul_div_assoc', e9 _ (64000 : ℝ), gA, gX,
            show (ε ^ 4)⁻¹ = ε ^ (-(4 : ℝ)) by rw [gd hε.le]; norm_cast,
            ← eZ hε]; norm_num
  have hclt := cW (fun n => Icc 1 n) (fun n => n) prob val id
    (by filter_upwards [hTp] with n h k hk _ _; simp only [prob]; have := (h k hk).1; positivity)
    (by filter_upwards [hTp] with n h k hk; exact (h k hk).2)
    hvar hmean hthird (exp (-21) / 2) (by positivity) (by
      filter_upwards [d1 100, c4,
        c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256))] with n hn hε hεlt
      rcases dh (by omega) hε hεlt with ⟨hK4, h20K, hkw⟩
      refine ⟨by omega, fun k hk => by
        rcases d2.mp hk with ⟨a, b⟩; exact d2.mpr ⟨by omega, by omega⟩, fun k hk => ?_⟩
      rcases hkw k hk with ⟨hlo, hhi⟩; have hTi : 1 / 2 ≤ (Tnk n k)⁻¹ := by
        simp only [Tnk, inv_div]; have h1 : 1 / 2 ≤ 1 - exp (-saddleScale n) ^ k := by
          rw [← ea]; linarith [ei.mpr (show (k : ℝ) * -saddleScale n ≤ -1 by linarith), c9]
        have hk1 : 1 ≤ k := dY (by omega) (d2.mp hk).1
        have h2 : 0 < 1 - exp (-saddleScale n) ^ (k * (n + 1)) :=
          eK.mpr (ex (d3 _).le (d9.mpr (by linarith))
            (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero n)))
        exact dY (by linarith : (1 / 2 : ℝ) ≤ (1 - exp (-saddleScale n) ^ k) / 1)
          (fQ (by linarith) h2 (by linarith [fU (d3 (-saddleScale n)) (k * (n + 1))]))
      refine ⟨by simp [val], by simp [val], by
        simp only [prob, eJ, pow_zero, eO]
        linarith [e5.mpr (by norm_num : (-21 : ℝ) ≤ 0)], ?_⟩
      simp only [prob, eO]
      calc exp (-21) / 2 = (1 / 2) * exp (-21) := by ring
        _ ≤ _ := em hTi (by rw [← ea]; exact ei.mpr (by linarith))
            (d3 _).le (by linarith))
  have hrep : ∀ᶠ n : ℕ in atTop, exp (-(n : ℝ) * saddleScale n) * (partitionCount n : ℝ) =
      ((Icc 1 n).prod (fun k => Tnk n k)) *
        (Fintype.piFinset (fun _ : Icc 1 n => range (n + 1))).sum (fun g =>
          if (Icc 1 n).attach.sum (fun k => k.1 * g k) = n
          then (Icc 1 n).attach.prod (fun k => prob n k.1 (g k)) else 0) := by
    filter_upwards [d1 1, hTp] with n hn htp
    set I := Icc 1 n; set Ω : Finset (I → ℕ) := Fintype.piFinset (fun _ : I => range (n + 1))
    have hbij : partitionCount n = (Ω.filter fun g => I.attach.sum (fun k => k.1 * g k) =
      n).card := by
      rw [partitionCount, ← card_univ]
      refine card_bij (fun (p : Nat.Partition n) _ (k : I) => Multiset.count k.1 p.parts) ?_ ?_ ?_
      · intro p _
        refine dZ.mpr ⟨ep.mpr fun ⟨k, hk⟩ => d8.mpr ?_, ?_⟩
        · by_cases hkm : k ∈ p.parts.toFinset
          · have hck : Multiset.count k p.parts * k ≤ n := dY
              (single_le_sum (f := fun j => Multiset.count j p.parts * j) (fun _ _ => fe _) hkm)
              (by rw [← af, p.parts_sum])
            have := Nat.le_mul_of_pos_right (Multiset.count k p.parts) (d2.mp hk).1
            dsimp only; omega
          · dsimp only
            rw [e8.mpr (mt ek.mpr hkm)]; omega
        · have hsub : p.parts.toFinset ⊆ I := fun k hk => by
            have hkm := ek.mp hk
            exact d2.mpr ⟨p.parts_pos hkm, p.parts_sum ▸ Multiset.le_sum_of_mem hkm⟩
          rw [sum_attach I (fun k => k * Multiset.count k p.parts),
            ← sum_subset hsub (fun k _ hk => by
              rw [e8.mpr (mt ek.mpr hk), eJ])]
          refine Eq.trans (d5 rfl fun _ _ => Nat.mul_comm _ _) ?_
          rw [← af, p.parts_sum]
      · intro p1 _ p2 _ h; ext1; ext k
        by_cases hk : k ∈ I
        · exact congr_fun h ⟨k, hk⟩
        · have h0 : ∀ p : Nat.Partition n, Multiset.count k p.parts = 0 := fun p =>
            e8.mpr fun hkm => hk
              (d2.mpr ⟨p.parts_pos hkm, p.parts_sum ▸ Multiset.le_sum_of_mem hkm⟩)
          rw [h0 p1, h0 p2]
      · intro g hg; rcases dZ.mp hg with ⟨_, hsum⟩
        let ms : Multiset ℕ := I.attach.sum (fun k => Multiset.replicate (g k) k.1)
        have hcnt : ∀ k : ℕ, Multiset.count k ms = if hk : k ∈ I then g ⟨k, hk⟩ else 0 := fun k =>
          by
          simp only [ms, Multiset.count_sum']; by_cases hk : k ∈ I
          · rw [dif_pos hk, ← fS I.attach _ (eG I ⟨k, hk⟩),
              Multiset.count_replicate_self, fI fun j hj => by
                rw [gD, if_neg (fun e => (ne_of_mem_erase hj) (Subtype.ext e))], e6]
          · rw [dif_neg hk]; exact fI fun j _ => by
              rw [gD, if_neg (fun (e : j.1 = k) => hk (e ▸ j.2))]
        have hpos : ∀ {k}, k ∈ ms → 0 < k := fun {k} hk => by
          have hc := fq.mpr hk; rw [hcnt k] at hc; by_cases hki : k ∈ I
          · exact (d2.mp hki).1
          · rw [dif_neg hki] at hc; omega
        have hms : ms.sum = n := by
          simp only [ms, Multiset.sum_sum, f9, fb, ← hsum]; exact d5 rfl fun _ _ => Nat.mul_comm _ _
        exact ⟨⟨ms, hpos, hms⟩, gp _, funext fun ⟨k, hk⟩ => by simp [hcnt k, hk]⟩
    rw [hbij, card_filter, gz, ed, ed]; refine d5 rfl fun g _ => ?_
    split_ifs with hs
    · simp only [fB, eO, prob, fX, prod_inv_distrib, prod_attach I (fun k => Tnk n k)]
      rw [← ez, mul_inv_cancel₀ (prod_ne_zero_iff.mpr fun k hk => (htp k hk).1.ne'),
        eY, Finset.prod_pow_eq_pow_sum, hs, ← ea]
      congr 1; ring
    · simp
  have hTlog : Tendsto (fun n : ℕ => (Icc 1 n).sum
      (fun k => log (1 - exp (-saddleScale n) ^ (k * (n + 1))))) atTop (nhds 0) := by
    refine eb ?_ (by simpa only [gN, eJ, ← neg_mul] using (c6 1).const_mul 2)
    filter_upwards [d1 10, c4, hpm_ev] with n _ hε hKε
    rw [fl, gC (sum_nonpos fun k hk => log_nonpos (eE.mpr (eB (d3 (-saddleScale n)).le
        (e5.mpr (by linarith))))
      (sub_le_self 1 (fU (d3 (-saddleScale n)) _).le)), ← sum_neg_distrib]
    calc _ ≤ (Icc 1 n).sum (fun _ => 2 * exp (-(n : ℝ) * saddleScale n)) := ee fun k hk =>
      by
            have hu : exp (-saddleScale n) ^ (k * (n + 1)) ≤ exp (-(n : ℝ) * saddleScale n) := by
              rw [← ea]; refine ei.mpr ?_
              have : n ≤ k * (n + 1) := dY (by omega) (Nat.le_mul_of_pos_left _ (d2.mp hk).1)
              linarith [dX (eA.mpr this) hε.le]
            exact dY (bq (by positivity) (dY hu (dY (ei.mpr (by linarith)) c9))) (by linarith)
      _ = 2 * ((n : ℝ) * exp (-(n : ℝ) * saddleScale n)) := by
          rw [fH, fP, show n + 1 - 1 = n by omega, fi]; ring
  have hprod_lim : Tendsto (fun n : ℕ => exp (-(π ^ 2 / (6 * saddleScale n))) *
      saddleScale n ^ (-(1 / 2 : ℝ)) * (Icc 1 n).prod (fun k => Tnk n k))
      atTop (nhds (1 / sqrt (2 * π))) := by
    have h1 := continuous_exp.continuousAt.tendsto.comp (hTlog.add (bx id (ff fun _ => le_rfl)))
    rw [e6, fm] at h1
    have h2 := h1.mul_const (1 / sqrt (2 * π)); rw [eY] at h2; refine h2.congr' ?_
    filter_upwards [d1 10, c4, hTp] with n _ hε htp
    simp only [Function.comp_apply, id]
    have hls : (Icc 1 n).sum (fun k => log (1 - exp (-saddleScale n) ^ (k * (n + 1)))) +
        (Icc 1 n).sum (fun k => -log (1 - exp (-saddleScale n) ^ k)) =
        (Icc 1 n).sum (fun k => log (Tnk n k)) := by
      rw [← el]; refine d5 rfl fun k hk => ?_
      have hu1 : 0 < 1 - exp (-saddleScale n) ^ k := eK.mpr
        (ex (d3 _).le (d9.mpr (by linarith)) (Nat.ne_of_gt (d2.mp hk).1))
      have hu2 : 0 < 1 - exp (-saddleScale n) ^ (k * (n + 1)) :=
        ((div_pos_iff.mp (htp k hk).1).resolve_right fun h => by linarith [h.2]).1
      simp only [Tnk]; rw [gZ hu2.ne' hu1.ne']; ring
    rw [← add_sub_assoc, hls, exp_sub, eP, exp_sum,
      show (Icc 1 n).prod (fun k => exp (log (Tnk n k))) = (Icc 1 n).prod (fun k => Tnk n k) from
        fF rfl fun k hk => exp_log (htp k hk).1,
      gZ hε.ne' (by positivity), sub_div, exp_sub,
      show exp (log (saddleScale n) / 2) = saddleScale n ^ (1 / 2 : ℝ) by
        rw [rpow_def_of_pos hε]; congr 1; ring,
      show exp (log (2 * π) / 2) = sqrt (2 * π) by
        rw [fN, rpow_def_of_pos (by positivity)]; congr 1; ring,
      gd hε.le]
    have : sqrt (2 * π) ≠ 0 := by positivity
    have : saddleScale n ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    have : exp (π ^ 2 / (6 * saddleScale n)) ≠ 0 := by positivity
    field_simp; rw [ez, ← eP, f6, fm, eO]
  have hfin := (hprod_lim.mul hclt).const_mul (2 * π ^ 2 / sqrt 3)
  rw [show 2 * π ^ 2 / sqrt 3 * ((1 / sqrt (2 * π)) *
      (sqrt 3 / (π * sqrt (2 * π)))) = 1 by
    have : sqrt (2 * π) ≠ 0 := by positivity
    have : sqrt 3 ≠ 0 := by positivity
    field_simp
    rw [fT (by positivity : 0 ≤ 2 * π)]] at hfin
  refine hfin.congr' ?_
  filter_upwards [d1 10, c4, hrep] with n hn hε hrepn
  set ε := saddleScale n; have hnp : 0 < (n : ℝ) := ec.mpr (by omega)
  simp only [id, df (Icc 1 n) n n (prob n) (val n), val]
  have hmul : (exp (-(π ^ 2 / (6 * ε))) * ε ^ (-(1 / 2 : ℝ)) * (Icc 1 n).prod (fun k =>
    Tnk n k)) *
      (ε ^ (-(3 / 2 : ℝ)) * (Fintype.piFinset (fun _ : Icc 1 n => range (n + 1))).sum (fun g =>
        if (Icc 1 n).attach.sum (fun k => k.1 * g k) = n
        then (Icc 1 n).attach.prod (fun k => prob n k.1 (g k)) else 0)) =
      exp (-(π * sqrt (2 * (n : ℝ) / 3))) * (ε ^ (-(2 : ℝ)) * (partitionCount n : ℝ)) := by
    have h1 : ε ^ (-(1 / 2 : ℝ)) * ε ^ (-(3 / 2 : ℝ)) = ε ^ (-(2 : ℝ)) := by
      rw [← eZ hε]; norm_num
    have h2 : (n : ℝ) * ε + π ^ 2 / (6 * ε) = π * sqrt (2 * (n : ℝ) / 3) := by
      rw [show π ^ 2 / (6 * ε) = (n : ℝ) * ε by
        dsimp only [ε]; rw [← c5 (by omega)]; field_simp,
        show (n : ℝ) * ε + (n : ℝ) * ε = π * (2 * (n : ℝ) / sqrt (6 * (n : ℝ))) by
          simp only [ε, saddleScale]; ring]
      congr 1; refine (div_eq_iff (by positivity)).mpr ?_
      rw [← gQ (by positivity), show 2 * (n : ℝ) / 3 * (6 * (n : ℝ)) = (2 * (n : ℝ)) ^ 2 by ring,
        gY (by positivity)]
    calc _ = exp (-(π ^ 2 / (6 * ε))) * (ε ^ (-(1 / 2 : ℝ)) * ε ^ (-(3 / 2 : ℝ))) *
            (exp (-(n : ℝ) * ε) * (partitionCount n : ℝ)) := by
          dsimp only [ε] at hrepn ⊢; rw [hrepn]; ring
      _ = (exp (-(π ^ 2 / (6 * ε))) * exp (-(n : ℝ) * ε)) * (ε ^ (-(2 : ℝ)) *
          (partitionCount n : ℝ)) := by
          rw [h1]; ring
      _ = _ := by rw [← eP, ← h2]; congr 2; ring
  dsimp only [ε, Function.comp_apply] at hmul ⊢
  rw [hmul, show saddleScale n ^ (-(2 : ℝ)) = 6 * (n : ℝ) / π ^ 2 by
    have h2 : saddleScale n ^ (-(2 : ℝ)) = (saddleScale n ^ 2)⁻¹ := by
      rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, gd hε.le, eW]
    have hne : saddleScale n ≠ 0 := hε.ne'; have hpn : π ≠ 0 := pi_ne_zero
    rw [h2, fg, ← c5 (by omega)]; field_simp]
  simp only [hardyRamanujanAsymptotic]; rw [gx]
  have : exp (π * sqrt (2 * (n : ℝ) / 3)) ≠ 0 := by positivity
  have hs3 : sqrt 3 ≠ 0 := by positivity
  have hpi : π ≠ 0 := pi_ne_zero; field_simp; rw [fT (by norm_num : (0 : ℝ) ≤ 3)]; ring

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
  have h1 := cv; have h2 := cC; refine ⟨h1, h2, ?_⟩
  have hε_tend : Tendsto saddleScale atTop (nhds 0) := c3
  have hε_pos : ∀ᶠ n in atTop, 0 < saddleScale n := by
    filter_upwards [d1 1] with n hn
    exact gG f0 (fy.mpr (by positivity))
  have hM_pos : ∀ᶠ n in atTop, 1 ≤ cutoffMult n :=
    by filter_upwards [hε_pos, hε_tend.eventually (gt_mem_nhds zero_lt_one)] with n h0 h1
       exact fG (mod_cast eU h0 h1.le (by norm_num))
  have hsum := h1.add h2
  rw [show (1 - eulerMascheroniConstant) + (1 - eulerMascheroniConstant) / 2 =
    3 * (1 - eulerMascheroniConstant) / 2 by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [hε_pos, hM_pos] with n hε hM
  have hMp : 0 < (cutoffMult n : ℝ) := ec.mpr hM
  rw [log_mul hε.ne' hMp.ne', log_mul (fy.mpr hε).ne' hMp.ne', log_sqrt hε.le]; ring
private def dl (M k m : ℕ) : ℕ := if m ≤ M then k * m else (k - 1) * m
private noncomputable def tZ (n k : ℕ) : ℝ := (range (n + 1)).sum fun m =>
    (exp (-saddleScale n)) ^ dl (cutoffMult n) k m
private lemma dn (n M : ℕ) (g : Icc 2 (n + 1) → ℕ) :
    let I := Icc 2 (n + 1)
    let mults : Finset ℕ := (I.attach.image g).filter (fun r => 1 ≤ r)
    let Wtrue : ℕ := I.attach.sum (fun k => k.1 * g k) - mults.sum id
    let What : ℕ := I.attach.sum (fun k => dl M k.1 (g k))
    let Rle : ℕ := (Icc 1 M).sum (fun m => if ∃ k : I, g k = m then m else 0)
    let Delta : ℕ := (mults.filter (fun m => M < m)).sum
      (fun m => m * ((I.attach.filter (fun k => g k = m)).card - 1))
    Wtrue + Rle = What + Delta ∧
      (Delta = 0 ↔ ∀ m : ℕ, M < m → ∀ k1 k2 : I, g k1 = m → g k2 = m → k1 = k2) := by
  intro I mults Wtrue What Rle Delta; have hfiber_true : I.attach.sum (fun k => k.1 * g k) =
      mults.sum (fun m => m * (I.attach.filter (fun k => g k = m)).sum (fun k => k.1)) := by
    have h0 : I.attach.sum (fun k => k.1 * g k) =
        (I.attach.filter (fun k => 1 ≤ g k)).sum (fun k => k.1 * g k) := by
      symm; refine sum_subset (filter_subset _ _) fun k _ hk => ?_
      have : g k = 0 := by simp only [dZ, eG, true_and] at hk; omega
      simp [this]
    rw [h0, ← sum_fiberwise_of_maps_to (s := I.attach.filter (fun k => 1 ≤ g k))
      (t := mults) (g := g) (fun k hk => dZ.mpr ⟨mem_image_of_mem g (eG _ k), (dZ.mp hk).2⟩)]
    refine d5 rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (dZ.mp hm).2
    have hfeq : (I.attach.filter (fun k => 1 ≤ g k)).filter (fun k => g k = m) =
        I.attach.filter (fun k => g k = m) := by
      ext k; simp only [dZ, eG, true_and]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [hfeq, ed]; exact d5 rfl fun k hk => by
      rw [(dZ.mp hk).2, Nat.mul_comm]
  have hfiber_hat : What = mults.sum (fun m =>
      if m ≤ M then m * (I.attach.filter (fun k => g k = m)).sum (fun k => k.1)
      else m * (I.attach.filter (fun k => g k = m)).sum (fun k => k.1 - 1)) := by
    have h0 : What = (I.attach.filter (fun k => 1 ≤ g k)).sum
        (fun k => dl M k.1 (g k)) := by
      symm; refine sum_subset (filter_subset _ _) fun k _ hk => ?_
      have : g k = 0 := by simp only [dZ, eG, true_and] at hk; omega
      simp [dl, this]
    rw [h0, ← sum_fiberwise_of_maps_to (s := I.attach.filter (fun k => 1 ≤ g k))
      (t := mults) (g := g) (fun k hk => dZ.mpr ⟨mem_image_of_mem g (eG _ k), (dZ.mp hk).2⟩)]
    refine d5 rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (dZ.mp hm).2
    have hfeq : (I.attach.filter (fun k => 1 ≤ g k)).filter (fun k => g k = m) =
        I.attach.filter (fun k => g k = m) := by
      ext k; simp only [dZ, eG, true_and]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [hfeq]; split_ifs with hle
    · rw [ed]; exact d5 rfl fun k hk => by
        have hg := (dZ.mp hk).2; simp [dl, hg, hle, Nat.mul_comm]
    · rw [ed]; exact d5 rfl fun k hk => by
        have hg := (dZ.mp hk).2; simp [dl, hg, hle, Nat.mul_comm]
  have hRle_eq : Rle = (mults.filter (fun m => m ≤ M)).sum id := by
    simp only [Rle]; have h1 : (Icc 1 M).sum (fun m => if ∃ k : I, g k = m then m else 0) =
        ((Icc 1 M).filter (fun m => ∃ k : I, g k = m)).sum id := by
      rw [sum_filter]; rfl
    rw [h1]; congr 1; ext m
    simp only [mults, dZ, d2, gT, eG, true_and]
    tauto
  have hmult_le : mults.sum id ≤ I.attach.sum (fun k => k.1 * g k) := by
    rw [hfiber_true]; refine ee fun m hm => ?_
    rcases gT.mp (dZ.mp hm).1 with ⟨k, _, rfl⟩
    have hk1 : 1 ≤ k.1 := by have := (d2.mp k.2).1; omega
    have hsum1 : 1 ≤ (I.attach.filter (fun j => g j = g k)).sum (fun j => j.1) :=
      dY hk1 (single_le_sum (f := fun j : I => j.1) (fun _ _ => fe _) (dZ.mpr ⟨eG _ k, rfl⟩))
    simpa using fj (g k) hsum1
  constructor
  · have hadd : What + Delta + mults.sum id = I.attach.sum (fun k => k.1 * g k) + Rle := by
      rw [hfiber_hat, hfiber_true, hRle_eq]; have hsp : ∀ f : ℕ → ℕ, mults.sum f =
          (mults.filter (fun m => m ≤ M)).sum f + (mults.filter (fun m => M < m)).sum f :=
        fun f => by
          have := (fx mults (fun m => m ≤ M) f).symm
          convert this using 3; ext m; simp
      rw [hsp (fun m => if m ≤ M then _ else _), hsp id,
        hsp (fun m => m * (I.attach.filter (fun k => g k = m)).sum (fun k => k.1))]
      have hL : (mults.filter (fun m => m ≤ M)).sum (fun m =>
          if m ≤ M then m * (I.attach.filter (fun k => g k = m)).sum (fun k => k.1)
          else m * (I.attach.filter (fun k => g k = m)).sum (fun k => k.1 - 1)) =
          (mults.filter (fun m => m ≤ M)).sum
            (fun m => m * (I.attach.filter (fun k => g k = m)).sum (fun k => k.1)) :=
        d5 rfl fun m hm => if_pos (dZ.mp hm).2
      have hR : (mults.filter (fun m => M < m)).sum (fun m =>
          if m ≤ M then m * (I.attach.filter (fun k => g k = m)).sum (fun k => k.1)
          else m * (I.attach.filter (fun k => g k = m)).sum (fun k => k.1 - 1)) +
          Delta + (mults.filter (fun m => M < m)).sum id =
          (mults.filter (fun m => M < m)).sum
            (fun m => m * (I.attach.filter (fun k => g k = m)).sum (fun k => k.1)) := by
        simp only [Delta, ← el]; refine d5 rfl fun m hm => ?_
        have hgt : M < m := (dZ.mp hm).2; rw [if_neg (by omega)]
        set F := I.attach.filter (fun k => g k = m); have hF1 : 1 ≤ F.card := by
          rcases gT.mp (dZ.mp (dZ.mp hm).1).1 with ⟨k, _, rfl⟩
          exact Finset.card_pos.mpr ⟨k, dZ.mpr ⟨eG _ k, rfl⟩⟩
        have hFs : F.sum (fun k => k.1 - 1) + F.card = F.sum (fun k => k.1) := by
          rw [card_eq_sum_ones, ← el]; exact d5 rfl fun k _ => by
            have := (d2.mp k.2).1; omega
        simp only [id]
        calc m * F.sum (fun k => k.1 - 1) + m * (F.card - 1) + m
            = m * (F.sum (fun k => k.1 - 1) + (F.card - 1 + 1)) := by ring
          _ = m * F.sum (fun k => k.1) := by rw [gc hF1, hFs]
      rw [hL]; linarith
    simp only [Wtrue]; omega
  · simp only [Delta, Finset.sum_eq_zero_iff, dZ, Nat.mul_eq_zero]
    constructor
    · intro h m hgt k1 k2 h1 h2
      have hm1 : 1 ≤ m := by omega
      have hmem : m ∈ mults := dZ.mpr ⟨gT.mpr ⟨k1, eG _ k1, h1⟩, hm1⟩
      rcases h m ⟨hmem, hgt⟩ with rfl | hcard
      · omega
      · by_contra hne
        have h2c : 2 ≤ (I.attach.filter (fun k => g k = m)).card :=
          one_lt_card.mpr ⟨k1, dZ.mpr ⟨eG _ k1, h1⟩, k2, dZ.mpr ⟨eG _ k2, h2⟩, hne⟩
        omega
    · intro h m ⟨_, hgt⟩
      right
      have hle1 : (I.attach.filter (fun k => g k = m)).card ≤ 1 :=
        card_le_one.mpr fun k1 hk1 k2 hk2 =>
          h m hgt k1 k2 (dZ.mp hk1).2 (dZ.mp hk2).2
      omega
private abbrev dp (n : ℕ) : Finset ℕ := Icc 2 (n + 1)
private noncomputable def dq (n : ℕ) : Finset (dp n → ℕ) :=
  Fintype.piFinset fun _ : dp n => range (n + 1)
private noncomputable def qp (n k m : ℕ) : ℝ :=
  (tZ n k)⁻¹ * exp (-saddleScale n) ^ dl (cutoffMult n) k m
private noncomputable def dt (n : ℕ) (g : dp n → ℕ) : ℝ :=
  (dp n).attach.prod fun k => qp n k.1 (g k)
private noncomputable def du (n : ℕ) (g : dp n → ℕ) : ℕ :=
  (dp n).attach.sum fun k => dl (cutoffMult n) k.1 (g k)
private noncomputable def dv (n : ℕ) (g : dp n → ℕ) : ℕ :=
  (Icc 1 (cutoffMult n)).sum fun m => if ∃ k : dp n, g k = m then m else 0
private noncomputable def dw (n : ℕ) (g : dp n → ℕ) : ℕ :=
  ((((dp n).attach.image g).filter (1 ≤ ·)).filter (cutoffMult n < ·)).sum fun m =>
    m * (((dp n).attach.filter fun k => g k = m).card - 1)
private noncomputable def dx (n : ℕ) : ℝ :=
  1 + (Icc 2 (cutoffMult n)).sum fun m => (m : ℝ) * (1 - (dp n).prod fun k => 1 - qp n k m)
private noncomputable def dy (n : ℕ) : ℝ :=
  (dq n).sum fun g => if du n g + dw n g = n + dv n g
    then dt n g * exp (saddleScale n * ((dv n g : ℝ) - (dw n g : ℝ))) else 0
private noncomputable def dz (n : ℕ) : ℝ :=
  (dq n).sum fun g => if du n g = n + Nat.floor (dx n) then dt n g else 0
private lemma dA (n k m : ℕ) : 0 ≤ qp n k m :=
  d7 (inv_nonneg.mpr (es fun _ _ => by positivity)) (by positivity)
private lemma dB (n : ℕ) (g : dp n → ℕ) : 0 ≤ dt n g :=
  gf fun _ _ => dA _ _ _
private lemma dC (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (dq n).sum (fun g => dt n g * (dp n).attach.prod (fun k => f k.1 (g k))) =
      (dp n).prod (fun k => (range (n + 1)).sum (fun r => qp n k r * f k r)) := by
  rw [← prod_attach (dp n), prod_sum]
  refine (sum_bij (fun g _ k => g k (eG _ k)) (fun g hg => ep.mpr fun k => mem_pi.mp hg k (eG _ k))
    (fun g1 _ g2 _ h => funext fun k => funext fun _ => congr_fun h k)
    (fun g hg => ⟨fun k _ => g k, mem_pi.mpr fun k _ => ep.mp hg k, funext fun _ => rfl⟩)
    fun g _ => by
      dsimp only [dt]
      rw [prod_attach (dp n).attach (fun x =>
        qp n x.1 (g x (eG _ x)) * f x.1 (g x (eG _ x))), ← fX]).symm
private lemma dD {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {r : ℕ} (hr : 1 ≤ r) (a b : ℕ) :
    (Icc a b).sum (fun m => q ^ (r * m)) =
      if a ≤ b then (q ^ (r * a) - q ^ (r * (b + 1))) / (1 - q ^ r) else 0 := by
  by_cases hab : a ≤ b
  · rw [if_pos hab]
    have hu1 : q ^ r < 1 := ex hq0 hq1 (show _ ≠ 0 by omega)
    have hc : (Icc a b).sum (fun m => q ^ (r * m)) =
        q ^ (r * a) * (range (b + 1 - a)).sum (fun j => (q ^ r) ^ j) := by
      rw [ed]; exact sum_bij (fun m _ => m - a) (fun m hm => d8.mpr (by have := d2.mp hm; omega))
        (fun x hx y hy h => by have := d2.mp hx; have := d2.mp hy; omega)
        (fun j hj => ⟨a + j, d2.mpr ⟨by omega, by have := d8.mp hj; omega⟩, by omega⟩)
        fun m hm => by
          rw [← gs, ← pow_add, ← gu]; congr 2; have := (d2.mp hm).1; omega
    rw [hc, dc hu1, ← gs, mul_div_assoc', go, eO, ← pow_add,
      show r * a + r * (b + 1 - a) = r * (b + 1) by rw [← gu]; congr 1; omega]
  · rw [if_neg hab]; exact fI fun m hm => by have := d2.mp hm; omega
private lemma dE {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {r : ℕ} (hr : 1 ≤ r) (a b : ℕ) :
    (Icc a b).sum (fun m => q ^ (r * m)) ≤ q ^ (r * a) / (1 - q ^ r) := by
  have hu1 : q ^ r < 1 := ex hq0 hq1 (show _ ≠ 0 by omega)
  rw [dD hq0 hq1 hr]; split_ifs
  · exact d0 (by linarith [eL hq0 (r * (b + 1))]) (by linarith)
  · exact fh (eL hq0 _) (by linarith)
private lemma dF :
    ∀ᶠ n in atTop, cutoffMult n < n ∧ 1 ≤ (n : ℝ) * saddleScale n ∧
      (n : ℝ) ≤ 2 / saddleScale n ^ 2 ∧
      ∀ k ∈ dp n,
        let ε := saddleScale n; let q := exp (-ε)
        1 ≤ tZ n k ∧ (range (n + 1)).sum (qp n k) = 1 ∧
        partPartitionFn n k - tZ n k = q ^ ((k - 1) * (n + 1)) / (1 - q ^ (k - 1)) ∧
        tZ n k ≤ partPartitionFn n k ∧
        partPartitionFn n k - tZ n k ≤ 2 / ε * exp (-(n : ℝ) * ε) ∧
        (tZ n k)⁻¹ ≤ 4 * (1 - q ^ (k - 1)) ∧ (tZ n k)⁻¹ ≤ 4 * (1 - q ^ k) := by
  filter_upwards [d1 1000, c4,
    c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256))] with n _ hε hεlt
  set ε := saddleScale n; set q := exp (-ε); set M := cutoffMult n
  have hq0 : 0 < q := d3 _; have hq1 : q < 1 := d9.mpr (by linarith)
  have hn_eq := c5 (by omega : 1 ≤ n)
  have hpi3 : (9 : ℝ) ≤ π ^ 2 := by nlinarith [cX]
  have hpi12 : π ^ 2 ≤ 12 := by
    have hm : MonotoneOn (fun t : ℝ => sin t - t + t ^ 3 / 6) (Set.Ici 0) :=
      eC (gB 0) (by fun_prop) (fun t _ => (((hasDerivAt_sin t).sub (et t)).add
          ((eX 3 t).div_const 6)).differentiableAt.differentiableWithinAt) fun t _ => by
        have hd : HasDerivAt (fun w : ℝ => sin w - w + w ^ 3 / 6) (cos t - 1 + t ^ 2 / 2) t :=
          (((hasDerivAt_sin t).sub (et t)).add
            ((eX 3 t).div_const 6)).congr_deriv (by norm_num; ring)
        rw [hd.deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
    have hs := hm Set.self_mem_Ici (show (0 : ℝ) ≤ π / 6 by positivity) (by positivity)
    simp only [sin_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, e6, Real.sin_pi_div_six] at hs
    have hc : (π / 6) ^ 3 ≤ (4 / 6 : ℝ) ^ 3 := d4 (by positivity) (by linarith [Real.pi_le_four]) 3
    exact (d4 f0.le (by linarith : π ≤ 10 / 3) 2).trans (by norm_num)
  have hn_ub : (n : ℝ) ≤ 2 / ε ^ 2 := by
    rw [← hn_eq, show π ^ 2 / (6 * ε ^ 2) = (π ^ 2 / 6) / ε ^ 2 by ring]
    exact d0 (by linarith) (by positivity)
  have hMn : M < n := by
    suffices (M : ℝ) < (n : ℝ) by exact_mod_cast this
    have h2 : (M : ℝ) ≤ 1 / ε ^ 2 := dY (fA (by positivity))
      (dY (fc hε (by linarith) (by norm_num : -(2 : ℝ) ≤ -(3 / 4)))
        (by rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, gd hε.le, eW, one_div]))
    linarith [show 1 / ε ^ 2 < π ^ 2 / (6 * ε ^ 2) by
      rw [show π ^ 2 / (6 * ε ^ 2) = (π ^ 2 / 6) / ε ^ 2 by ring]
      exact div_lt_div_of_pos_right (by linarith) (by positivity)]
  have hnε : 1 ≤ (n : ℝ) * ε := (fd hε).mp (by
    rw [← hn_eq, eI hε (by positivity)]
    linarith [dX hpi3 hε.le, dX (show 6 * ε ≤ 9 by linarith) hε.le])
  refine ⟨hMn, hnε, hn_ub, fun k hk => ?_⟩
  have hk2 := (d2.mp hk).1; have h1le : 1 ≤ tZ n k := by
    simpa [tZ, dl] using single_le_sum (f := fun m => q ^ dl M k m)
      (fun _ _ => by positivity) (d8.mpr (fO n))
  have hqk1 : 0 < 1 - q ^ (k - 1) := by linarith [ex hq0.le hq1 (show k - 1 ≠ 0 by omega)]
  have hqk : 0 < 1 - q ^ k := by linarith [ex hq0.le hq1 (show k ≠ 0 by omega)]
  have hZd : partPartitionFn n k - tZ n k = q ^ ((k - 1) * (n + 1)) / (1 - q ^ (k - 1)) := by
    have hu : range (n + 1) = range (M + 1) ∪ Icc (M + 1) n := by
      ext m; simp only [d8, mem_union, d2]; omega
    have hd : Disjoint (range (M + 1)) (Icc (M + 1) n) := disjoint_left.mpr fun _ a b => by
      have := d8.mp a; have := d2.mp b; omega
    have hs1 : (range (M + 1)).sum (fun m => q ^ dl M k m) = (1 - q ^ (k * (M + 1))) / (1 -
      q ^ k) := by
      rw [d5 rfl fun m hm => show q ^ dl M k m = (q ^ k) ^ m by
        rw [dl, if_pos (by have := d8.mp hm; omega), gs],
        dc (by linarith) (M + 1), ← gs]
    have hs2 : (Icc (M + 1) n).sum (fun m => q ^ dl M k m) =
        (q ^ ((k - 1) * (M + 1)) - q ^ ((k - 1) * (n + 1))) / (1 - q ^ (k - 1)) := by
      rw [d5 rfl fun m hm => show q ^ dl M k m = q ^ ((k - 1) * m) by
        rw [dl, if_neg (by have := (d2.mp hm).1; omega)],
        dD hq0.le hq1 (by omega), if_pos (by omega)]
    simp only [partPartitionFn, tZ]; rw [hu, sum_union hd, hs1, hs2]; ring
  have herr : partPartitionFn n k - tZ n k ≤ 2 / ε * exp (-(n : ℝ) * ε) := by
    rw [hZd]; have h1 : q ^ ((k - 1) * (n + 1)) ≤ exp (-(n : ℝ) * ε) := by
      simp only [q, ← ea]; refine ei.mpr ?_
      have : n ≤ (k - 1) * (n + 1) := dY (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      linarith [dX (eA.mpr this) hε.le]
    have h2 : ε / 2 ≤ 1 - q ^ (k - 1) := dY (da hε.le (by linarith))
      (by linarith [eh hq0.le hq1.le (by omega : 1 ≤ k - 1)])
    calc _ ≤ exp (-(n : ℝ) * ε) / (ε / 2) := fE (d3 _).le h1 (gm hε) h2
      _ = 2 / ε * exp (-(n : ℝ) * ε) := by field_simp
  have hinv_k : (tZ n k)⁻¹ ≤ 2 * (1 - q ^ k) := by
    have h1 : (1 - q ^ (k * (n + 1))) / (1 - q ^ k) ≤ tZ n k := by
      rw [gs, ← dc (show q ^ k < 1 by linarith)]; exact ee fun m _ => by
        rw [← gs]; unfold dl; split_ifs
        · exact le_rfl
        · exact eh hq0.le hq1.le (Nat.mul_le_mul_right m (by omega))
    have h3 : 1 / 2 ≤ 1 - q ^ (k * (n + 1)) := by
      have : q ^ (k * (n + 1)) ≤ exp (-1) := by
        simp only [q, ← ea]; refine ei.mpr ?_
        have : n ≤ k * (n + 1) := dY (by omega) (Nat.le_mul_of_pos_left _ (by omega))
        linarith [dX (eA.mpr this) hε.le]
      linarith [c9]
    exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by
      have := dW (dY (d0 h3 hqk.le) h1) (by positivity : 0 ≤ 2 * (1 - q ^ k))
      have h21 : 2 * (1 - q ^ k) * (1 / 2 / (1 - q ^ k)) = 1 := by
        have : 1 - q ^ k ≠ 0 := by linarith
        field_simp
      linarith)
  have hinv_k1 : (tZ n k)⁻¹ ≤ 4 * (1 - q ^ (k - 1)) := by
    have hke : q ^ k = q ^ (k - 1) * q := by rw [← pow_succ, show k - 1 + 1 = k by omega]
    have hk1' : 1 - q ^ k = (1 - q ^ (k - 1)) + q ^ (k - 1) * (1 - q) := by rw [hke]; ring
    have ha : q ^ (k - 1) * (1 - q) ≤ 1 - q := e4 (by linarith) (eB hq0.le hq1.le)
    have hb : q ^ (k - 1) ≤ q := by simpa using eh hq0.le hq1.le (by omega : 1 ≤ k - 1)
    linarith
  have hpsum : (range (n + 1)).sum (qp n k) = 1 := by
    unfold qp; rw [← ed]; exact inv_mul_cancel₀ (by linarith)
  exact ⟨h1le, hpsum, hZd, by linarith [fh (eL hq0.le ((k - 1) * (n + 1))) hqk1.le], herr,
    by linarith, by linarith⟩
private lemma dG :
    Tendsto (fun n : ℕ => (dp n).sum (fun k => log (partPartitionFn n k) - log (tZ n k)))
      atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => saddleScale n * dx n - lowerTailScaledMean n) atTop (nhds 0) ∧
    (∀ᶠ n in atTop, 1 ≤ dx n ∧ saddleScale n * dx n ≤ -log (saddleScale n)) := by
  have hlog : Tendsto (fun n : ℕ => (dp n).sum
      (fun k => log (partPartitionFn n k) - log (tZ n k))) atTop (nhds 0) := by
    refine eb ?_ (by simpa only [eJ, ← neg_mul] using (c6 2).const_mul 2)
    filter_upwards [d1 10, c4, dF] with n _ hε ⟨_, hnε, _, hzb⟩
    rw [ey (es fun k hk =>
      eE.mpr (log_le_log (by linarith [(hzb k hk).1]) (hzb k hk).2.2.2.1))]
    have hinv : 1 / saddleScale n ≤ (n : ℝ) := (fd hε).mpr hnε
    calc _ ≤ (dp n).sum (fun _ => 2 / saddleScale n * exp (-(n : ℝ) * saddleScale n)) :=
          ee fun k hk => by
            rcases hzb k hk with ⟨h1, _, _, hle, herr, _, _⟩; rw [← gZ (by linarith) (by linarith)]
            refine dY (log_le_sub_one_of_pos (gG (by linarith) (by linarith))) ?_
            rw [div_sub_one (by linarith)]; exact dY (gW (by linarith) h1) herr
      _ = 2 * (n : ℝ) * (1 / saddleScale n) * exp (-(n : ℝ) * saddleScale n) := by
          rw [fH, fP, show n + 1 + 1 - 2 = n by omega, fi]; ring
      _ ≤ 2 * ((n : ℝ) ^ 2 * exp (-(n : ℝ) * saddleScale n)) := by
          have := dX (dW hinv (by positivity : 0 ≤ 2 * (n : ℝ))) (d3 (-(n : ℝ) * saddleScale n)).le
          linarith [show 2 * (n : ℝ) * (n : ℝ) * exp (-(n : ℝ) * saddleScale n) =
            2 * ((n : ℝ) ^ 2 * exp (-(n : ℝ) * saddleScale n)) by ring]
  have hmu : Tendsto (fun n : ℕ => saddleScale n * dx n - lowerTailScaledMean n) atTop (nhds 0) :=
    by
    refine eb ?_
      (by simpa only [e6, eJ, ← neg_mul] using c3.add ((c6 3).const_mul 2))
    filter_upwards [d1 10, c4,
      c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)), dF] with
      n _ hε hεlt ⟨hMn, _, _, hzb⟩
    set ε := saddleScale n; set q := exp (-ε); set M := cutoffMult n; set I := dp n
    have hM1 : 1 ≤ M := fG (mod_cast eU hε (by linarith) (by norm_num))
    have hIcc : Icc 1 M = insert 1 (Icc 2 M) := by ext m; simp only [d2, gl]; omega
    have hdiff : ε * dx n - lowerTailScaledMean n =
        ε * I.prod (fun k => 1 - (partPartitionFn n k)⁻¹ * q ^ k) +
        ε * (Icc 2 M).sum (fun m => (m : ℝ) *
          (I.prod (fun k => 1 - (partPartitionFn n k)⁻¹ * q ^ (k * m)) -
           I.prod (fun k => 1 - qp n k m))) := by
      have h1not : (1 : ℕ) ∉ Icc 2 M := by simp
      have hmu_eq : dx n = 1 + (Icc 2 M).sum (fun m => (m : ℝ) *
          (1 - I.prod (fun k => 1 - qp n k m))) := rfl
      have hlt_eq : lowerTailScaledMean n =
          ε * (1 - I.prod (fun k => 1 - (partPartitionFn n k)⁻¹ * q ^ k) +
            (Icc 2 M).sum (fun m => (m : ℝ) *
              (1 - I.prod (fun k => 1 - (partPartitionFn n k)⁻¹ * q ^ (k * m))))) := by
        change ε * (Icc 1 M).sum (fun m => (m : ℝ) *
          (1 - I.prod (fun k => 1 - (partPartitionFn n k)⁻¹ * q ^ (k * m)))) = _
        rw [hIcc, sum_insert h1not, fB, eY]; simp only [eO]
      rw [hmu_eq, hlt_eq]
      have hsub : (Icc 2 M).sum (fun m => (m : ℝ) * (1 - I.prod (fun k => 1 - qp n k m))) -
          (Icc 2 M).sum (fun m => (m : ℝ) *
            (1 - I.prod (fun k => 1 - (partPartitionFn n k)⁻¹ * q ^ (k * m)))) =
          (Icc 2 M).sum (fun m => (m : ℝ) *
            (I.prod (fun k => 1 - (partPartitionFn n k)⁻¹ * q ^ (k * m)) -
             I.prod (fun k => 1 - qp n k m))) := by
        rw [← eu]; exact d5 rfl fun m _ => by ring
      linarith [congr_arg (ε * ·) hsub]
    have hqk1 : ∀ r : ℕ, q ^ r ≤ 1 := fun _ =>
      eB (d3 _).le (d9.mpr (by linarith)).le
    have hp1 : |I.prod (fun k => 1 - (partPartitionFn n k)⁻¹ * q ^ k)| ≤ 1 := by
      have h0 : ∀ k ∈ I, 0 ≤ 1 - (partPartitionFn n k)⁻¹ * q ^ k := fun k hk =>
        eE.mpr (mul_le_one₀ (gk
          (by linarith [(hzb k hk).1, (hzb k hk).2.2.2.1])) (eL (d3 _).le k) (hqk1 k))
      rw [d6 (gf h0)]
      exact gV h0 fun k hk => sub_le_self 1 (d7
        (inv_nonneg.mpr (by linarith [(hzb k hk).1, (hzb k hk).2.2.2.1])) (eL (d3 _).le k))
    have hpm : ∀ m ∈ Icc 2 M, |I.prod (fun k => 1 - (partPartitionFn n k)⁻¹ * q ^ (k * m)) -
        I.prod (fun k => 1 - qp n k m)| ≤ (n : ℝ) * (2 / ε * exp (-(n : ℝ) * ε)) := fun m hm => by
      have hmM := (d2.mp hm).2
      refine dY (cw I (fun k => (partPartitionFn n k)⁻¹ * q ^ (k * m)) (fun k => qp n k m)
        (fun k hk => d7 (inv_nonneg.mpr
          (by linarith [(hzb k hk).1, (hzb k hk).2.2.2.1])) (eL (d3 _).le _))
        (fun k hk => mul_le_one₀ (gk
          (by linarith [(hzb k hk).1, (hzb k hk).2.2.2.1])) (by positivity) (hqk1 _))
        (fun k _ => dA n k m)
        (fun k hk => by
          unfold qp dl; rw [if_pos hmM]
          exact mul_le_one₀ (gk (hzb k hk).1) (eL (d3 _).le _) (hqk1 _))) ?_
      calc _ ≤ I.sum (fun _ => 2 / ε * exp (-(n : ℝ) * ε)) := ee fun k hk => by
              rcases hzb k hk with ⟨h1, _, _, hle, herr, _, _⟩; unfold qp dl; rw [if_pos hmM]
              change |(partPartitionFn n k)⁻¹ * q ^ (k * m) - (tZ n k)⁻¹ * q ^ (k * m)| ≤ _
              rw [← sub_mul, fs, eR (fU (d3 _) _),
                gC (sub_nonpos.mpr (inv_anti₀ (by linarith) hle)), neg_sub,
                inv_sub_inv (by linarith) (by linarith)]
              exact dY (eo (fh (by linarith) (d7 (by linarith) (by linarith)))
                (hqk1 _)) (dY (gW (by linarith)
                  (one_le_mul_of_one_le_of_one_le h1 (by linarith))) herr)
        _ = _ := by rw [fH, fP, show n + 1 + 1 - 2 = n by omega, fi]
    rw [fl, hdiff]; refine dY (e7 _ _) (eM ?_ ?_)
    · rw [fs, eR hε]; exact eo hε.le hp1
    · rw [fs, eR hε]
      calc _ ≤ ε * (Icc 2 M).sum (fun _ => (n : ℝ) * ((n : ℝ) * (2 / ε * exp (-(n : ℝ) * ε)))) :=
            dW (dY (fK _ _) (ee fun m hm => by
              rw [fs, d6 (ef m)]
              exact em (eA.mpr (by have := (d2.mp hm).2; omega)) (hpm m hm) (fu _) (ef n))) hε.le
        _ ≤ ε * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * (2 / ε * exp (-(n : ℝ) * ε))))) := by
            rw [fH, fi]
            exact dW (dX (by exact_mod_cast (show (Icc 2 M).card ≤ n by rw [fP]; omega))
              (by positivity)) hε.le
        _ = 2 * ((n : ℝ) ^ 3 * exp (-(n : ℝ) * ε)) := by field_simp
  refine ⟨hlog, hmu, ?_⟩
  set cγ := (1 - eulerMascheroniConstant) / 2
  filter_upwards [c4, c3.eventually (gt_mem_nhds (d3 (-(4 * (|cγ| + 2))))), dF,
    hmu.eventually (Metric.ball_mem_nhds 0 gE),
    dual_euler_mascheroni_saddle_limit.2.1.eventually (Metric.ball_mem_nhds cγ gE)] with
    n hε hεlt ⟨hMn, _, _, hzb⟩ hmu1 hlt1
  refine ⟨le_add_of_nonneg_right (es fun m hm => d7 (ef m)
    (eE.mpr (gV (fun k hk => by
      have h1 : qp n k m ≤ (range (n + 1)).sum (qp n k) := gS (fun r _ => dA n k r)
          (d8.mpr (by have := (d2.mp hm).2; omega))
      have h2 : (range (n + 1)).sum (qp n k) = 1 := (hzb k hk).2.1
      linarith)
      fun k _ => by linarith [dA n k m]))), ?_⟩
  have hmu1' : |saddleScale n * dx n - lowerTailScaledMean n| < 1 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hmu1
  have hlt1' : |lowerTailScaledMean n -
      (cγ + log (sqrt (saddleScale n) * (cutoffMult n : ℝ)))| < 1 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hlt1
  clear hmu1 hlt1; have hmu1 := hmu1'; have hlt1 := hlt1'
  have hM1 : 1 ≤ cutoffMult n := fG (mod_cast eU hε
      (dY hεlt.le (e5.mpr (by linarith [fu cγ]))) (by norm_num))
  have hlg : log (saddleScale n) < -(4 * (|cγ| + 2)) := by
    simpa only [log_exp] using log_lt_log hε hεlt
  have hlogM3 : log (sqrt (saddleScale n) * (cutoffMult n : ℝ)) ≤
      -(1 / 4 : ℝ) * log (saddleScale n) := by
    calc log (sqrt (saddleScale n) * (cutoffMult n : ℝ))
        ≤ log (saddleScale n ^ (-(1 / 4 : ℝ))) := log_le_log (by positivity) (by
          calc sqrt (saddleScale n) * (cutoffMult n : ℝ)
              ≤ saddleScale n ^ (1 / 2 : ℝ) * saddleScale n ^ (-(3 / 4 : ℝ)) := by
                rw [fN]; exact dW (fA (by positivity)) (by positivity)
            _ = saddleScale n ^ (-(1 / 4 : ℝ)) := by rw [← eZ hε]; norm_num)
      _ = -(1 / 4 : ℝ) * log (saddleScale n) := log_rpow hε _
  linarith [(abs_lt.mp hmu1).2, (abs_lt.mp hlt1).2, le_abs_self cγ, fu cγ]
private lemma dH {t : ℝ} (ht : 0 ≤ t) : t ^ 3 * exp (-t) ≤ 2 := by
  have he3 : (27 : ℝ) * exp (-3) ≤ 2 := by
    have : (2.7 : ℝ) ^ 3 ≤ exp 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, ea]
      exact d4 (by norm_num) ((by norm_num : (2.7 : ℝ) ≤ 2.7182818283).trans exp_one_gt_d9.le) 3
    have hm := dX (show (27 : ℝ) ≤ 2 * exp 3 by linarith) (d3 (-3)).le
    rwa [ez, ← eP, f6, fm, eO] at hm
  have hd : ∀ s : ℝ, HasDerivAt (fun w : ℝ => w ^ 3 * exp (-w)) (s ^ 2 * (3 - s) * exp (-s)) s :=
    fun s => ((eX 3 s).mul ((f5 s).exp)).congr_deriv (by push_cast; ring)
  by_cases ht3 : t ≤ 3
  · exact dY (monotoneOn_of_deriv_nonneg (f := fun w : ℝ => w ^ 3 * exp (-w))
      (convex_Icc 0 3) (by fun_prop) (fun _ _ => by fun_prop) (fun s hs => by
        rw [interior_Icc] at hs; rw [(hd s).deriv]
        exact d7 (d7 (ew s) (by linarith [hs.2])) (d3 _).le)
      ⟨ht, ht3⟩ ⟨by norm_num, le_rfl⟩ ht3) (by norm_num; exact he3)
  · exact dY (antitoneOn_of_deriv_nonpos (f := fun w : ℝ => w ^ 3 * exp (-w))
      (gB 3) (by fun_prop) (fun _ _ => by fun_prop) (fun s hs => by
        have hs3 : (3 : ℝ) < s := by simpa only [gO, Set.mem_Ioi] using hs
        rw [(hd s).deriv]; exact mul_nonpos_of_nonpos_of_nonneg (gJ (ew s) (by linarith)) (d3 _).le)
      Set.self_mem_Ici (show (3 : ℝ) ≤ t by linarith) (by linarith)) (by norm_num; exact he3)
private lemma dI :
    ∀ᶠ n in atTop, ∀ k ∈ dp n,
      let ε := saddleScale n
      let μ := (range (n + 1)).sum (fun m => qp n k m * (dl (cutoffMult n) k m : ℝ))
      let σ2 := (range (n + 1)).sum (fun m => qp n k m * ((dl (cutoffMult n) k m : ℝ) - μ) ^ 2)
      let τ := (range (n + 1)).sum (fun m => qp n k m * |(dl (cutoffMult n) k m : ℝ) - μ| ^ 3)
      μ ≤ 16 / ε ∧ σ2 ≤ 256 / ε ^ 2 ∧ τ ≤ 32768 / ε ^ 3 := by
  filter_upwards [d1 1000, c4, dF] with n _ hε ⟨_, _, _, hzb⟩ k hk
  have hk2 := (d2.mp hk).1; rcases hzb k hk with ⟨h1le, hps, _, _, _, hinv_k1, hinv_k⟩
  intro ε μ σ2 τ; set q := exp (-ε)
  have hq0 : 0 < q := d3 _; have hq1 : q < 1 := d9.mpr (by linarith)
  have hgeom : ∀ r : ℕ, 1 ≤ r →
      (range (n + 1)).sum (fun m => ((r * m : ℕ) : ℝ) ^ 1 * q ^ (r * m)) ≤ (2 / ε) / (1 - q ^ r) ∧
      (range (n + 1)).sum (fun m => ((r * m : ℕ) : ℝ) ^ 2 * q ^ (r * m)) ≤ (32 / ε ^ 2) / (1 -
        q ^ r) ∧
      (range (n + 1)).sum (fun m => ((r * m : ℕ) : ℝ) ^ 3 * q ^ (r * m)) ≤ (96 / ε ^ 3) / (1 -
        q ^ r) :=
    fun r hr => by
      set u := q ^ r; have hu0 : 0 < u := fU hq0 r
      have hu1 : u < 1 := ex hq0.le hq1 (show r ≠ 0 by omega); have h1u : 0 < 1 - u := by linarith
      rcases dd u n with ⟨hg1, hg2, hg3⟩
      have hn1' : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast fO n
      have hru : (r : ℝ) * u / (1 - u) ≤ 1 / ε := (di hε r hr).1
      have hue : u = exp (-((r : ℝ) * ε)) := by simp only [u, q, ← ea]; congr 1; ring
      have hrp : ∀ d ∈ ({2, 3} : Finset ℕ), (r : ℝ) ^ d * u / (1 - u) ^ d ≤ 16 / ε ^ d :=
        fun d hd => by
        have hd3 : d ≤ 3 := by simp at hd; omega
        by_cases hrε : (r : ℝ) * ε ≤ 1
        · have hug : (1 / 3 : ℝ) ≤ u := dY (show (1 / 3 : ℝ) ≤ exp (-1) by
            rw [gx, fg]; exact eD (d3 1)
              (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤
                3))) (by rw [hue]; exact ei.mpr (by linarith))
          have h1 : (r : ℝ) / (1 - u) ≤ 3 / ε := dY (show _ ≤ 3 * ((r : ℝ) * u / (1 - u)) by
            rw [show 3 * ((r : ℝ) * u / (1 - u)) = (3 * u) * ((r : ℝ) / (1 - u)) by ring]
            exact fa (by positivity) (by linarith))
            (by linarith [dW hru (by norm_num : (0 : ℝ) ≤ 3),
              show 3 * (1 / ε) = 3 / ε by ring])
          simp only [gl, fw] at hd; rcases hd with rfl | rfl
          · calc (r : ℝ) ^ 2 * u / (1 - u) ^ 2 =
                ((r : ℝ) * u / (1 - u)) * ((r : ℝ) / (1 - u)) := by
                  rw [div_mul_div_comm, sq (1 - u)]; congr 1; ring
              _ ≤ (1 / ε) * (3 / ε) := em hru h1 (by positivity) (by positivity)
              _ ≤ 16 / ε ^ 2 := by
                  rw [show (1 / ε) * (3 / ε) = 3 / ε ^ 2 by ring]
                  exact d0 (by norm_num) (by positivity)
          · calc (r : ℝ) ^ 3 * u / (1 - u) ^ 3 =
                ((r : ℝ) * u / (1 - u)) * ((r : ℝ) / (1 - u)) ^ 2 := by
                  rw [div_pow, div_mul_div_comm]; congr 1 <;> ring
              _ ≤ (1 / ε) * (3 / ε) ^ 2 :=
                  em hru (d4 (by positivity) h1 2) (by positivity) (by
                    positivity)
              _ ≤ 16 / ε ^ 3 := by
                  rw [show (1 / ε) * (3 / ε) ^ 2 = 9 / ε ^ 3 by ring]
                  exact d0 (by norm_num) (by positivity)
        · have h1u2 : 1 / 2 ≤ 1 - u := by
            linarith [show u ≤ exp (-1) by rw [hue]; exact ei.mpr (by linarith), c9]
          have hxd : ((r : ℝ) * ε) ^ d * u ≤ 2 := by
            rw [hue]; exact dY (dX
              (pow_le_pow_right₀ (by linarith) hd3) (d3 _).le) (dH (by linarith))
          have h2d : (2 : ℝ) ^ d ≤ 8 := by
            simp only [gl, fw] at hd; rcases hd with rfl | rfl <;> norm_num
          calc _ ≤ (r : ℝ) ^ d * u / (1 / 2 : ℝ) ^ d :=
                fE (by positivity) le_rfl (by positivity) (d4 (by norm_num)
                  h1u2 d)
            _ = (2 : ℝ) ^ d * (((r : ℝ) * ε) ^ d * u) / ε ^ d := by
                have : ε ^ d ≠ 0 := gg d hε.ne'
                rw [f3, one_div, inv_pow, div_inv_eq_mul]; field_simp
            _ ≤ 16 / ε ^ d := d0
                (by linarith [em h2d hxd (by positivity) (by norm_num : (0 : ℝ) ≤
                  8)]) (by positivity)
      have hfac : ∀ d : ℕ, (range (n + 1)).sum (fun m => ((r * m : ℕ) : ℝ) ^ d * q ^ (r * m)) =
          (r : ℝ) ^ d * (range (n + 1)).sum (fun m => (m : ℝ) ^ d * u ^ m) := fun d => by
        rw [ed]; exact d5 rfl fun _ _ => by simp only [u, gs, gP, f3]; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [hfac 1, gN, eH h1u]; simp_rw [gN]
        have hm : (1 - u) ^ 2 * (range (n + 1)).sum (fun m => (m : ℝ) * u ^ m) ≤ u := by
          rw [hg1]; linarith [show 0 ≤ u ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * (1 - u) +
            u) by positivity]
        refine dY ((eH h1u).mpr ?_) (dY hru (d0 (by
          norm_num) hε.le))
        linarith [dW hm (ef r),
          show (r : ℝ) * ((1 - u) ^ 2 * (range (n + 1)).sum (fun m => (m : ℝ) * u ^ m)) =
            (r : ℝ) * (range (n + 1)).sum (fun m => (m : ℝ) * u ^ m) * (1 - u) * (1 - u) by ring]
      · rw [hfac 2, eH h1u]
        have hm : (1 - u) ^ 3 * (range (n + 1)).sum (fun m => (m : ℝ) ^ 2 * u ^ m) ≤ 2 * u := by
          rw [hg2]; have : 0 ≤ u ^ (n + 1) * (((n + 1 : ℕ) : ℝ) ^ 2 * (1 - u) ^ 2 +
            2 * ((n + 1 : ℕ) : ℝ) * u * (1 - u) + u * (1 + u)) := by positivity
          linarith [dW (show 1 + u ≤ 2 by linarith) hu0.le]
        refine dY (show _ ≤ 2 * ((r : ℝ) ^ 2 * u / (1 - u) ^ 2) by
          rw [mul_div_assoc', eH (by positivity)]
          linarith [dW hm (ew (r : ℝ)),
            show (r : ℝ) ^ 2 * ((1 - u) ^ 3 * (range (n + 1)).sum (fun m => (m : ℝ) ^ 2 * u ^ m)) =
              (r : ℝ) ^ 2 * (range (n + 1)).sum (fun m => (m : ℝ) ^ 2 * u ^ m) * (1 - u) * (1 -
                u) ^ 2 by ring]) ?_
        linarith [hrp 2 (by simp), show 2 * (16 / ε ^ 2) = 32 / ε ^ 2 by ring]
      · rw [hfac 3, eH h1u]
        have hm : (1 - u) ^ 4 * (range (n + 1)).sum (fun m => (m : ℝ) ^ 3 * u ^ m) ≤ 6 * u := by
          rw [hg3]
          have : 0 ≤ u ^ (n + 1) * (((n + 1 : ℕ) : ℝ) ^ 3 * (1 - u) ^ 3 +
            3 * ((n + 1 : ℕ) : ℝ) ^ 2 * u * (1 - u) ^ 2 +
            3 * ((n + 1 : ℕ) : ℝ) * u * (1 + u) * (1 - u) +
            u * (1 + 4 * u + u ^ 2)) := by positivity
          linarith [dW (show 1 + 4 * u + u ^ 2 ≤ 6 by linarith [eB hu0.le hu1.le (n := 2)]) hu0.le]
        refine dY (show _ ≤ 6 * ((r : ℝ) ^ 3 * u / (1 - u) ^ 3) by
          rw [mul_div_assoc', eH (by positivity)]
          linarith [dW hm (by positivity : 0 ≤ (r : ℝ) ^ 3),
            show (r : ℝ) ^ 3 * ((1 - u) ^ 4 * (range (n + 1)).sum (fun m => (m : ℝ) ^ 3 * u ^ m)) =
              (r : ℝ) ^ 3 * (range (n + 1)).sum (fun m => (m : ℝ) ^ 3 * u ^ m) * (1 - u) * (1 -
                u) ^ 3 by ring]) ?_
        linarith [hrp 3 (by simp), show 6 * (16 / ε ^ 3) = 96 / ε ^ 3 by ring]
  have hqk : 0 < 1 - q ^ k := by linarith [ex hq0.le hq1 (show k ≠ 0 by omega)]
  have hqk1 : 0 < 1 - q ^ (k - 1) := by linarith [ex hq0.le hq1 (show k - 1 ≠ 0 by omega)]
  have hcomb : ∀ d : ℕ, ∀ C : ℝ, 0 ≤ C →
      (range (n + 1)).sum (fun m => ((k * m : ℕ) : ℝ) ^ d * q ^ (k * m)) ≤ C / (1 - q ^ k) →
      (range (n + 1)).sum (fun m => (((k - 1) * m : ℕ) : ℝ) ^ d * q ^ ((k - 1) * m)) ≤ C / (1 -
        q ^ (k - 1)) →
      (range (n + 1)).sum (fun m => qp n k m * (dl (cutoffMult n) k m : ℝ) ^ d) ≤ 8 * C :=
    fun d C hC h1 h2 => by
      have hZp : 0 ≤ (tZ n k)⁻¹ := inv_nonneg.mpr (by linarith)
      calc _ ≤ (tZ n k)⁻¹ * (C / (1 - q ^ k) + C / (1 - q ^ (k - 1))) := by
            have hsum_le : (range (n + 1)).sum (fun m => q ^ dl (cutoffMult n) k m *
                (dl (cutoffMult n) k m : ℝ) ^ d) ≤
                (range (n + 1)).sum (fun m => ((k * m : ℕ) : ℝ) ^ d * q ^ (k * m)) +
                (range (n + 1)).sum (fun m => (((k - 1) * m : ℕ) : ℝ) ^ d * q ^ ((k - 1) * m)) := by
              rw [← el]; refine ee fun m _ => ?_
              simp only [dl]; split_ifs <;> rw [e9 (q ^ _)]
              · exact le_add_of_nonneg_right (by positivity)
              · exact le_add_of_nonneg_left (by positivity)
            have hqpf : (range (n + 1)).sum (fun m => qp n k m * (dl (cutoffMult n) k m : ℝ) ^ d) =
                (tZ n k)⁻¹ * (range (n + 1)).sum (fun m => q ^ dl (cutoffMult n) k m *
                  (dl (cutoffMult n) k m : ℝ) ^ d) := by
              rw [ed]; exact d5 rfl fun m _ => by simp only [qp, q, ε, ez]
            rw [hqpf]; exact dW (hsum_le.trans (eM h1 h2)) hZp
        _ ≤ 4 * (1 - q ^ k) * (C / (1 - q ^ k)) + 4 * (1 - q ^ (k - 1)) * (C / (1 - q ^ (k -
            1))) := by
            rw [gu]; exact eM (dX hinv_k (by positivity)) (dX hinv_k1 (by positivity))
        _ = 8 * C := by field_simp; ring
  rcases hgeom k (by omega) with ⟨ha1, ha2, ha3⟩
  rcases hgeom (k - 1) (by omega) with ⟨hb1, hb2, hb3⟩
  have hμ : μ ≤ 16 / ε := by
    simpa [pow_one, show 8 * (2 / ε) = 16 / ε by ring] using hcomb 1 _ (by positivity) ha1 hb1
  have he2 : (range (n + 1)).sum (fun m => qp n k m * (dl (cutoffMult n) k m : ℝ) ^ 2) ≤ 256 /
    ε ^ 2 := by
    simpa [show 8 * (32 / ε ^ 2) = 256 / ε ^ 2 by ring] using hcomb 2 _ (by positivity) ha2 hb2
  have he3 : (range (n + 1)).sum (fun m => qp n k m * (dl (cutoffMult n) k m : ℝ) ^ 3) ≤ 768 /
    ε ^ 3 := by
    simpa [show 8 * (96 / ε ^ 3) = 768 / ε ^ 3 by ring] using hcomb 3 _ (by positivity) ha3 hb3
  have hσ2 : σ2 ≤ 256 / ε ^ 2 := by
    have : σ2 = (range (n + 1)).sum (fun m => qp n k m * (dl (cutoffMult n) k m : ℝ) ^ 2) -
      μ ^ 2 := by
      simp only [σ2, show ∀ m, qp n k m * ((dl (cutoffMult n) k m : ℝ) - μ) ^ 2 =
        qp n k m * (dl (cutoffMult n) k m : ℝ) ^ 2 - 2 * μ * (qp n k m *
          (dl (cutoffMult n) k m : ℝ)) +
          μ ^ 2 * qp n k m from fun _ => by ring, el, eu, ← ed, hps]
      change _ - 2 * μ * μ + μ ^ 2 * 1 = _; ring
    linarith [ew μ]
  have hμ0 : 0 ≤ μ := es fun m _ => d7 (dA n k m) (by positivity)
  have hμ3 : μ ^ 3 ≤ 4096 / ε ^ 3 := dY (d4 hμ0 hμ 3) (by rw [show (16 /
    ε) ^ 3 = 4096 / ε ^ 3 by ring])
  refine ⟨hμ, hσ2, ?_⟩
  calc τ ≤ (range (n + 1)).sum (fun m => qp n k m * (4 * ((dl (cutoffMult n) k m : ℝ) ^ 3 +
    μ ^ 3))) := ee fun m _ => dW (cZ (ef _) (es fun r _ => d7 (dA n k r) (ef _))) (dA n k m)
    _ = 4 * (range (n + 1)).sum (fun m => qp n k m * (dl (cutoffMult n) k m : ℝ) ^ 3) + 4 *
        μ ^ 3 := by
        simp_rw [gu, el, ← gr, hps, ed]
        congr 1; · exact d5 rfl fun _ _ => by ring
        · ring
    _ ≤ 32768 / ε ^ 3 := by
        linarith [show 4 * (768 / ε ^ 3) + 4 * (4096 / ε ^ 3) = 19456 / ε ^ 3 by ring,
          d0 (by norm_num : (19456 : ℝ) ≤ 32768) (by positivity : 0 ≤ ε ^ 3)]
private lemma dJ :
    ∀ᶠ n in atTop, ∀ k ∈ dp n,
      Nat.floor (32 * saddleScale n ^ (-(1 / 4 : ℝ)) * (-log (saddleScale n))) + 2 < k →
      ∀ d : ℕ, 1 ≤ d → d ≤ 3 →
        let u := exp (-saddleScale n) ^ k
        let G : ℝ := if d = 1 then (k : ℝ) * u / (1 - u)
          else if d = 2 then (k : ℝ) ^ 2 * u * (1 + u) / (1 - u) ^ 2
          else (k : ℝ) ^ 3 * u * (1 + 4 * u + u ^ 2) / (1 - u) ^ 3
        |(range (n + 1)).sum (fun m => qp n k m * (dl (cutoffMult n) k m : ℝ) ^ d) - G| ≤
          saddleScale n ^ 12 := by
  filter_upwards [d1 1000, c4, c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1024)),
    dF] with n _ hε hεlt ⟨hMn, _, hn_ub, hzb⟩ k hk hk0
  rcases d2.mp hk with ⟨hk2, hkn1⟩; rcases hzb k hk with ⟨h1le, hps, hZd, _, _, _, _⟩
  set ε := saddleScale n; set q := exp (-ε); set M := cutoffMult n; set u := q ^ k
  have hq0 : 0 < q := d3 _; have hq1 : q < 1 := d9.mpr (by linarith)
  have hu0 : 0 < u := fU hq0 k; have hu1 : u < 1 := ex hq0.le hq1 (show k ≠ 0 by omega)
  have h1u : 0 < 1 - u := by linarith
  have hlp : 0 < -log ε := neg_pos.mpr (log_neg hε (by linarith))
  have htail : q ^ ((k - 1) * (M + 1)) ≤ ε ^ 32 := by
    have hk_g : 32 * ε ^ (-(1 / 4 : ℝ)) * (-log ε) < ((k - 1 : ℕ) : ℝ) := by
      have h2 : (Nat.floor (32 * ε ^ (-(1 / 4 : ℝ)) * (-log ε)) : ℝ) + 1 ≤ ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_sub_one_of_lt (Nat.lt_of_succ_lt hk0))
      linarith [eN (32 * ε ^ (-(1 / 4 : ℝ)) * (-log ε))]
    have hm := dX (em hk_g.le
      (show ε ^ (-(3 / 4 : ℝ)) ≤ ((M + 1 : ℕ) : ℝ) by
        push_cast; exact (eN _).le)
      (by positivity) (by positivity)) hε.le
    have hc : ε ^ (-(1 / 4 : ℝ)) * ε ^ (-(3 / 4 : ℝ)) * ε = 1 := by
      rw [← eZ hε, show -(1 / 4 : ℝ) + -(3 / 4 : ℝ) = -1 by norm_num, gw, inv_mul_cancel₀ hε.ne']
    rw [show q ^ ((k - 1) * (M + 1)) = exp (-((((k - 1) * (M + 1) : ℕ) : ℝ) * ε)) by
      simp only [q, ← ea]; congr 1; ring,
      show ε ^ 32 = exp (-(32 * (-log ε))) by
        rw [show -(32 * (-log ε)) = (32 : ℕ) * log ε by ring, ea, exp_log hε]]
    refine ei.mpr (neg_le_neg ?_); rw [gP]
    calc 32 * (-log ε) = 32 * (-log ε) * (ε ^ (-(1 / 4 : ℝ)) * ε ^ (-(3 / 4 : ℝ)) * ε) := by
          rw [hc, eO]
      _ = 32 * ε ^ (-(1 / 4 : ℝ)) * (-log ε) * ε ^ (-(3 / 4 : ℝ)) * ε := by ring
      _ ≤ ((k - 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * ε := hm
  have huM : u ^ (M + 1) ≤ ε ^ 32 := dY (by
    rw [← gs]
    exact eh hq0.le hq1.le (Nat.mul_le_mul_right _ (by omega))) htail
  have hqi : ∀ r : ℕ, 1 ≤ r → 1 / (1 - q ^ r) ≤ 2 / ε := fun r hr => by
    calc 1 / (1 - q ^ r) ≤ 1 / (ε / 2) := eD (gm hε)
          (dY (da hε.le (by linarith)) (by linarith [eh hq0.le hq1.le hr]))
      _ = 2 / ε := by ring
  have hinv_d : |(tZ n k)⁻¹ - (1 - u)| ≤ 4 * ε ^ 31 := by
    have hdZ : |tZ n k - (1 - u)⁻¹| ≤ 4 * ε ^ 31 := by
      have hid : tZ n k - (1 - u)⁻¹ = -u ^ (M + 1) / (1 - u) +
          (q ^ ((k - 1) * (M + 1)) - q ^ ((k - 1) * (n + 1))) / (1 - q ^ (k - 1)) := by
        have hpf : partPartitionFn n k = (1 - u ^ (M + 1)) / (1 - u) +
            q ^ ((k - 1) * (M + 1)) / (1 - q ^ (k - 1)) := by
          simp only [partPartitionFn, u, q, M, ε, gs]
        have hsu : (1 - u ^ (M + 1)) / (1 - u) - (1 - u)⁻¹ = -u ^ (M + 1) / (1 - u) := by
          have : 1 - u ≠ 0 := h1u.ne'; field_simp; ring
        have hZd' : partPartitionFn n k - tZ n k = q ^ ((k - 1) * (n + 1)) / (1 - q ^ (k - 1)) :=
          hZd
        rw [show tZ n k = partPartitionFn n k - q ^ ((k - 1) * (n + 1)) / (1 - q ^ (k - 1)) by
          linarith [hZd'], hpf]
        have : 1 - q ^ (k - 1) ≠ 0 := (eK.mpr (ex hq0.le hq1 (by omega))).ne'
        have : 1 - u ≠ 0 := h1u.ne'; field_simp; ring
      have hqk1 : 0 < 1 - q ^ (k - 1) := by linarith [ex hq0.le hq1 (show k - 1 ≠ 0 by omega)]
      have hle : q ^ ((k - 1) * (n + 1)) ≤ q ^ ((k - 1) * (M + 1)) :=
        eh hq0.le hq1.le (fj _ (by omega))
      rw [hid]; refine dY (e7 _ _) ?_
      have hda : |-u ^ (M + 1) / (1 - u)| = u ^ (M + 1) * (1 / (1 - u)) := by
        rw [neg_div, gy, d6 (by positivity), div_eq_mul_one_div]
      have hdb : |(q ^ ((k - 1) * (M + 1)) - q ^ ((k - 1) * (n + 1))) / (1 - q ^ (k - 1))| =
          (q ^ ((k - 1) * (M + 1)) - q ^ ((k - 1) * (n + 1))) * (1 / (1 - q ^ (k - 1))) := by
        rw [d6 (fh (by linarith) hqk1.le), div_eq_mul_one_div]
      rw [hda, hdb]
      calc u ^ (M + 1) * (1 / (1 - u)) +
            (q ^ ((k - 1) * (M + 1)) - q ^ ((k - 1) * (n + 1))) * (1 / (1 - q ^ (k - 1)))
          ≤ ε ^ 32 * (2 / ε) + ε ^ 32 * (2 / ε) := eM
            (em huM (hqi k (by omega)) (by positivity) (by positivity))
            (em (dY (sub_le_self _ (by positivity)) htail)
              (hqi (k - 1) (by omega)) (by positivity) (by positivity))
        _ = 4 * ε ^ 31 := by field_simp; ring
    rw [show (tZ n k)⁻¹ - (1 - u) = (tZ n k)⁻¹ - ((1 - u)⁻¹)⁻¹ by rw [inv_inv],
      inv_sub_inv (by linarith) (by positivity), abs_div,
      eR (fr (by linarith) (inv_pos.mpr h1u)), f7]
    exact dY (gW (fu _)
      (one_le_mul_of_one_le_of_one_le h1le ((one_le_inv₀ h1u).mpr (by linarith)))) hdZ
  have h1e : ∀ j : ℕ, (1 : ℝ) ≤ 1 / ε ^ j := fun j =>
    (one_le_div (by positivity)).mpr (eB hε.le (by linarith))
  have hn1_u : ((n + 1 : ℕ) : ℝ) ≤ 3 / ε ^ 2 := by
    push_cast; linarith [h1e 2, show 2 / ε ^ 2 + 1 / ε ^ 2 = 3 / ε ^ 2 by ring]
  have hk_u : (k : ℝ) ≤ 3 / ε ^ 2 := dY (eA.mpr hkn1) hn1_u
  have hM_u : ((M + 1 : ℕ) : ℝ) ≤ 3 / ε ^ 2 := dY (eA.mpr (by omega)) hn1_u
  let G : ℕ → ℝ := fun d => if d = 1 then (k : ℝ) * u / (1 - u)
    else if d = 2 then (k : ℝ) ^ 2 * u * (1 + u) / (1 - u) ^ 2
    else (k : ℝ) ^ 3 * u * (1 + 4 * u + u ^ 2) / (1 - u) ^ 3
  have herr : ∀ d : ℕ, 1 ≤ d → d ≤ 3 →
      |(range (n + 1)).sum (fun m => qp n k m * (dl M k m : ℝ) ^ d) - G d| ≤ ε ^ 12 :=
        fun d hd1 hd3 => by
    have hu_s : range (n + 1) = range (M + 1) ∪ Icc (M + 1) n := by
      ext m; simp only [d8, mem_union, d2]; omega
    have hd_s : Disjoint (range (M + 1)) (Icc (M + 1) n) := disjoint_left.mpr fun _ a b => by
      have := d8.mp a; have := d2.mp b; omega
    have hvb : ∀ m ≤ n, ((k * m : ℕ) : ℝ) ^ d ≤ 729 / ε ^ 12 := fun m hm => by
      have h1 : ((k * m : ℕ) : ℝ) ≤ 9 / ε ^ 4 := by
        have hmr : (m : ℝ) ≤ 3 / ε ^ 2 := dY (by exact_mod_cast (show m ≤ n + 1 by omega)) hn1_u
        rw [gP]; linarith [em hk_u hmr
          (by positivity) (by positivity), show (3 / ε ^ 2) * (3 / ε ^ 2) = 9 / ε ^ 4 by ring]
      exact dY (d4 (by positivity) h1 d) (dY (pow_le_pow_right₀
        (dY (h1e 4) (d0 (by norm_num) (by positivity))) hd3)
        (by rw [show (9 / ε ^ 4) ^ 3 = 729 / ε ^ 12 by ring]))
    have htb : |(Icc (M + 1) n).sum (fun m => qp n k m * (dl M k m : ℝ) ^ d)| ≤ 2187 * ε ^ 18 := by
      rw [d6 (es fun m _ => d7 (dA n k m) (by positivity))]
      calc _ ≤ (Icc (M + 1) n).sum (fun _ => ε ^ 32 * (729 / ε ^ 12)) := ee fun m hm => by
              rcases d2.mp hm with ⟨hm1, hmn⟩; unfold qp dl; rw [if_neg (by omega : ¬ m ≤ M)]
              exact em (dY (e4 (by positivity) (gk h1le)) (dY (show q ^ ((k - 1) * m) ≤
                  q ^ ((k - 1) * (M + 1)) from eh hq0.le hq1.le (fj (k -
                      1) hm1)) htail)) (dY (d4 (by positivity)
                (eA.mpr (Nat.mul_le_mul_right m (by omega))) d) (hvb m hmn))
                (by positivity) (by positivity)
        _ ≤ (3 / ε ^ 2) * (ε ^ 32 * (729 / ε ^ 12)) := by
            rw [fH, fi]; exact dX
              (dY (by exact_mod_cast (show (Icc (M + 1) n).card ≤ n + 1 by rw [fP]; omega)) hn1_u)
              (by positivity)
        _ = 2187 * ε ^ 18 := by field_simp; ring
    have hib : |((tZ n k)⁻¹ - (1 - u)) * (k : ℝ) ^ d *
        (range (M + 1)).sum (fun m => (m : ℝ) ^ d * u ^ m)| ≤ 8748 * ε ^ 17 := by
      have hsnn : 0 ≤ (k : ℝ) ^ d * (range (M + 1)).sum (fun m => (m : ℝ) ^ d * u ^ m) :=
        d7 (by positivity) (es fun m _ => by positivity)
      rw [ez, fs, d6 hsnn]
      have hs : (k : ℝ) ^ d * (range (M + 1)).sum (fun m => (m : ℝ) ^ d * u ^ m) ≤
          (3 / ε ^ 2) * (729 / ε ^ 12) := by
        rw [ed]; refine dY (ee fun m hm => show _ ≤ 729 / ε ^ 12 by
          rw [← ez, ← f3, ← gP]
          exact dY (eo (by positivity) (eB hu0.le hu1.le)) (hvb m (by have := d8.mp hm; omega))) ?_
        rw [fH, fi, card_range]; exact dX hM_u (by positivity)
      calc |(tZ n k)⁻¹ - (1 - u)| * ((k : ℝ) ^ d * (range (M + 1)).sum fun m => (m : ℝ) ^ d * u ^ m)
          ≤ 4 * ε ^ 31 * ((3 / ε ^ 2) * (729 / ε ^ 12)) := em hinv_d hs hsnn (by positivity)
        _ = 8748 * ε ^ 17 := by field_simp; ring
    rcases dd u M with ⟨hg1, hg2, hg3⟩
    have htr : |(1 - u) * (k : ℝ) ^ d * (range (M + 1)).sum (fun m => (m : ℝ) ^ d * u ^ m) - G d| ≤
        20000 * ε ^ 17 := by
      have hu1u : 1 - u ≤ 1 := by linarith
      have hM1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast fO M
      have h1ui := hqi k (by omega); have hne : 1 - u ≠ 0 := h1u.ne'
      have hm1e : ∀ c : ℝ, 0 ≤ c → ∀ a b : ℕ, a ≤ b → c / ε ^ a ≤ c / ε ^ b := fun c hc a b hab =>
        by
        rw [eI (by positivity) (by positivity)]
        exact dW (eh hε.le (by linarith) hab) hc
      interval_cases d
      · simp only [G, if_pos rfl, gN]
        rw [show (1 - u) * (k : ℝ) * (range (M + 1)).sum (fun m => (m : ℝ) * u ^ m) - (k : ℝ) * u /
          (1 - u) =
          -((k : ℝ) * u ^ (M + 1) * (((M + 1 : ℕ) : ℝ) * (1 - u) + u) * (1 / (1 - u))) by
            field_simp; linarith [congr_arg ((k : ℝ) * ·) hg1], gy, d6 (by positivity)]
        have hp : ((M + 1 : ℕ) : ℝ) * (1 - u) + u ≤ 4 / ε ^ 2 := by
          linarith [eo (ef (M + 1)) hu1u, h1e 2,
            show 3 / ε ^ 2 + 1 / ε ^ 2 = 4 / ε ^ 2 by ring]
        calc _ ≤ (3 / ε ^ 2) * ε ^ 32 * (4 / ε ^ 2) * (2 / ε) := em (em
              (em hk_u huM (by positivity) (by positivity)) hp (by positivity) (by
                positivity))
              h1ui (by positivity) (by positivity)
          _ = 24 * ε ^ 27 := by field_simp; ring
          _ ≤ 20000 * ε ^ 17 := by
              have hp17 := eh hε.le (by linarith) (by omega : 17 ≤ 27)
              linarith [show 0 < ε ^ 17 by positivity]
      · simp only [G, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        set P2 := ((M + 1 : ℕ) : ℝ) ^ 2 * (1 - u) ^ 2 +
          2 * ((M + 1 : ℕ) : ℝ) * u * (1 - u) + u * (1 + u)
        have hPu : P2 ≤ 18 / ε ^ 4 := by
          have ha : ((M + 1 : ℕ) : ℝ) ^ 2 * (1 - u) ^ 2 ≤ 9 / ε ^ 4 :=
            dY (eo (by positivity) (eB h1u.le hu1u))
              (by have h := d4 (ef (M + 1)) hM_u 2
                  rwa [show (3 / ε ^ 2) ^ 2 = 9 / ε ^ 4 by ring] at h)
          have hb : 2 * ((M + 1 : ℕ) : ℝ) * u * (1 - u) ≤ 6 / ε ^ 4 := dY
            (show 2 * ((M + 1 : ℕ) : ℝ) * u * (1 - u) ≤ 6 / ε ^ 2 by
              have h0 : 2 * ((M + 1 : ℕ) : ℝ) * (u * (1 - u)) ≤ 2 * ((M + 1 : ℕ) : ℝ) :=
                eo (by positivity) (mul_le_one₀ hu1.le h1u.le hu1u)
              linarith [show 2 * (3 / ε ^ 2) = 6 / ε ^ 2 by ring])
            (hm1e 6 (by norm_num) 2 4 (by omega))
          have hc2 : u * (1 + u) ≤ 2 / ε ^ 4 := by
            linarith [e4 (show 0 ≤ 1 + u by linarith) hu1.le, h1e 4,
              show 2 * (1 / ε ^ 4) = 2 / ε ^ 4 by ring]
          have h17 : 9 / ε ^ 4 + 6 / ε ^ 4 + 2 / ε ^ 4 ≤ 18 / ε ^ 4 := by
            rw [show 9 / ε ^ 4 + 6 / ε ^ 4 + 2 / ε ^ 4 = 17 / ε ^ 4 by ring]
            exact d0 (by norm_num) (by positivity)
          linarith
        have hsr2 : (range (M + 1)).sum (fun m => (m : ℝ) ^ 2 * u ^ m) =
            (u * (1 + u) - u ^ (M + 1) * P2) / (1 - u) ^ 3 :=
          (eq_div_iff (gg 3 hne)).mpr (by rw [e9]; exact hg2)
        change |(1 - u) * (k : ℝ) ^ 2 * (range (M + 1)).sum (fun m => (m : ℝ) ^ 2 * u ^ m) -
          (k : ℝ) ^ 2 * u * (1 + u) / (1 - u) ^ 2| ≤ _
        rw [show (1 - u) * (k : ℝ) ^ 2 * (range (M + 1)).sum (fun m => (m : ℝ) ^ 2 * u ^ m) -
            (k : ℝ) ^ 2 * u * (1 + u) / (1 - u) ^ 2 =
            -((k : ℝ) ^ 2 * u ^ (M + 1) * P2 * (1 / (1 - u)) ^ 2) by rw [hsr2]; field_simp; ring,
          gy, d6 (by positivity)]
        calc _ ≤ (3 / ε ^ 2) ^ 2 * ε ^ 32 * (18 / ε ^ 4) * (2 / ε) ^ 2 := em (em
              (em (d4 (by positivity) hk_u 2) huM (by positivity) (by
                positivity))
              hPu (by positivity) (by positivity)) (d4 (by positivity) h1ui 2)
              (by positivity) (by positivity)
          _ = 648 * ε ^ 22 := by field_simp; ring
          _ ≤ 20000 * ε ^ 17 := by
              have hp17 := eh hε.le (by linarith) (by omega : 17 ≤ 22)
              linarith [show 0 < ε ^ 17 by positivity]
      · simp only [G, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
        set P3 := ((M + 1 : ℕ) : ℝ) ^ 3 * (1 - u) ^ 3 +
          3 * ((M + 1 : ℕ) : ℝ) ^ 2 * u * (1 - u) ^ 2 +
          3 * ((M + 1 : ℕ) : ℝ) * u * (1 + u) * (1 - u) + u * (1 + 4 * u + u ^ 2)
        have hPu : P3 ≤ 80 / ε ^ 6 := by
          have hu11 : u * (1 - u) ≤ 1 := mul_le_one₀ hu1.le h1u.le hu1u
          have hu12 : u * (1 - u) ^ 2 ≤ 1 := mul_le_one₀ hu1.le (ew _) (eB h1u.le hu1u)
          have ha : ((M + 1 : ℕ) : ℝ) ^ 3 * (1 - u) ^ 3 ≤ 27 / ε ^ 6 :=
            (eo (by positivity) (eB h1u.le hu1u)).trans
              ((d4 (by positivity) hM_u 3).trans (by ring_nf; exact le_rfl))
          have hsq : ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 9 / ε ^ 4 :=
            (d4 (by positivity) hM_u 2).trans (by ring_nf; exact le_rfl)
          have hb : 3 * ((M + 1 : ℕ) : ℝ) ^ 2 * u * (1 - u) ^ 2 ≤ 27 / ε ^ 6 :=
            (show _ ≤ 27 / ε ^ 4 by
              have := eo (show 0 ≤ 3 * ((M + 1 : ℕ) : ℝ) ^ 2 by positivity) hu12
              linarith [show 3 * (9 / ε ^ 4) = 27 / ε ^ 4 by ring]).trans
              (hm1e 27 (by norm_num) 4 6 (by omega))
          have hc3 : 3 * ((M + 1 : ℕ) : ℝ) * u * (1 + u) * (1 - u) ≤ 18 / ε ^ 6 :=
            (show _ ≤ 18 / ε ^ 2 by
              have h2u : (1 + u) * (u * (1 - u)) ≤ 2 := (eo (by linarith) hu11).trans (by linarith)
              have := dW h2u (show 0 ≤ 3 * ((M + 1 : ℕ) : ℝ) by positivity)
              linarith [show 6 * (3 / ε ^ 2) = 18 / ε ^ 2 by ring]).trans
              (hm1e 18 (by norm_num) 2 6 (by omega))
          have hd3 : u * (1 + 4 * u + u ^ 2) ≤ 6 / ε ^ 6 := by
            have : u * (1 + 4 * u + u ^ 2) ≤ 6 :=
              (e4 (by positivity) hu1.le).trans (by linarith [eB hu0.le hu1.le (n := 2)])
            linarith [h1e 6, show 6 * (1 / ε ^ 6) = 6 / ε ^ 6 by ring]
          have h78 : 27 / ε ^ 6 + 27 / ε ^ 6 + 18 / ε ^ 6 + 6 / ε ^ 6 ≤ 80 / ε ^ 6 := by
            rw [show 27 / ε ^ 6 + 27 / ε ^ 6 + 18 / ε ^ 6 + 6 / ε ^ 6 = 78 / ε ^ 6 by ring]
            exact d0 (by norm_num) (by positivity)
          linarith
        rw [show (1 - u) * (k : ℝ) ^ 3 * _ - _ = -((k : ℝ) ^ 3 * u ^ (M + 1) * P3 * (1 / (1 -
          u)) ^ 3) by
          field_simp; linarith [congr_arg ((k : ℝ) ^ 3 * ·) hg3], gy, d6 (by positivity)]
        calc _ ≤ (3 / ε ^ 2) ^ 3 * ε ^ 32 * (80 / ε ^ 6) * (2 / ε) ^ 3 := em (em
              (em (d4 (by positivity) hk_u 3) huM (by positivity) (by
                positivity))
              hPu (by positivity) (by positivity)) (d4 (by positivity) h1ui 3)
              (by positivity) (by positivity)
          _ = 17280 * ε ^ 17 := by field_simp; ring
          _ ≤ 20000 * ε ^ 17 := by linarith [show 0 < ε ^ 17 by positivity]
    have hhd : (range (M + 1)).sum (fun m => qp n k m * (dl M k m : ℝ) ^ d) =
        (tZ n k)⁻¹ * (k : ℝ) ^ d * (range (M + 1)).sum (fun m => (m : ℝ) ^ d * u ^ m) := by
      rw [ed]; refine d5 rfl fun m hm => ?_
      have hmM : m ≤ M := by have := d8.mp hm; omega
      unfold qp dl; rw [if_pos hmM, gP, f3]
      have hqm : exp (-saddleScale n) ^ (k * m) = u ^ m := by simp only [u, q, ε, gs]
      rw [hqm]; ring
    rw [hu_s, sum_union hd_s, hhd]; set sM := (range (M + 1)).sum (fun m => (m : ℝ) ^ d * u ^ m)
    set C := (Icc (M + 1) n).sum (fun m => qp n k m * (dl M k m : ℝ) ^ d)
    rw [show (tZ n k)⁻¹ * (k : ℝ) ^ d * sM + C - G d =
      (((tZ n k)⁻¹ - (1 - u)) * (k : ℝ) ^ d * sM + ((1 - u) * (k : ℝ) ^ d * sM - G d)) + C by ring]
    have h32 : 32000 * ε ^ 17 ≤ ε ^ 12 := by
      rw [show 32000 * ε ^ 17 = (32000 * ε ^ 5) * ε ^ 12 by ring]
      exact e4 (by positivity) (by linarith [d4 hε.le hεlt.le 5])
    have h18 : ε ^ 18 ≤ ε ^ 17 := eh hε.le (by linarith) (by omega)
    refine (e7 _ _).trans ((eM (e7 _ _) le_rfl).trans ?_)
    calc |((tZ n k)⁻¹ - (1 - u)) * (k : ℝ) ^ d * sM| + |(1 - u) * (k : ℝ) ^ d * sM - G d| + |C|
        ≤ 8748 * ε ^ 17 + 20000 * ε ^ 17 + 2187 * ε ^ 18 := eM (eM hib htr) htb
      _ ≤ 32000 * ε ^ 17 := by
          have : 0 ≤ ε ^ 17 := by positivity
          linarith
      _ ≤ ε ^ 12 := h32
  exact fun d hd1 hd3 => herr d hd1 hd3
private lemma dK :
    ∀ᶠ n in atTop, ∀ k ∈ dp n,
      Nat.floor (32 * saddleScale n ^ (-(1 / 4 : ℝ)) * (-log (saddleScale n))) + 2 < k →
        let q := exp (-saddleScale n)
        let μ := (range (n + 1)).sum (fun m => qp n k m * (dl (cutoffMult n) k m : ℝ))
        let σ2 := (range (n + 1)).sum (fun m => qp n k m * ((dl (cutoffMult n) k m : ℝ) - μ) ^ 2)
        let τ := (range (n + 1)).sum (fun m => qp n k m * |(dl (cutoffMult n) k m : ℝ) - μ| ^ 3)
        |μ - (k : ℝ) * q ^ k / (1 - q ^ k)| ≤ saddleScale n ^ 12 ∧
        |σ2 - (k : ℝ) ^ 2 * q ^ k / (1 - q ^ k) ^ 2| ≤ saddleScale n ^ 10 ∧
        τ ≤ 40 * ((k : ℝ) ^ 3 * q ^ k * (1 + q ^ k) / (1 - q ^ k) ^ 3) + 20 * saddleScale n ^ 12 :=
          by
  filter_upwards [c4, c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1024)),
    dF, dI, dJ] with n hε hεlt ⟨_, _, _, hzb⟩ huniv herr k hk hk0
  have hps := (hzb k hk).2.1
  set ε := saddleScale n; set q := exp (-ε); set M := cutoffMult n; set u := q ^ k
  have hq0 : 0 < q := d3 _; have hq1 : q < 1 := d9.mpr (by linarith)
  have hu0 : 0 < u := fU hq0 k; have hu1 : u < 1 := ex hq0.le hq1 (by have := (d2.mp hk).1; omega)
  have h1e : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr (by linarith)
  have h1u : 0 < 1 - u := by linarith
  have he1 : |(range (n + 1)).sum (fun m => qp n k m * (dl M k m : ℝ)) -
      (k : ℝ) * u / (1 - u)| ≤ ε ^ 12 := by
    simpa only [if_true, gN] using herr k hk hk0 1 (by omega) (by omega)
  have he2 : |(range (n + 1)).sum (fun m => qp n k m * (dl M k m : ℝ) ^ 2) -
      (k : ℝ) ^ 2 * u * (1 + u) / (1 - u) ^ 2| ≤ ε ^ 12 := by
    simpa only [show (2 : ℕ) ≠ 1 by omega, if_false, if_true] using
      herr k hk hk0 2 (by omega) (by omega)
  have he3 : |(range (n + 1)).sum (fun m => qp n k m * (dl M k m : ℝ) ^ 3) -
      (k : ℝ) ^ 3 * u * (1 + 4 * u + u ^ 2) / (1 - u) ^ 3| ≤ ε ^ 12 := by
    simpa only [show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, if_false] using
      herr k hk hk0 3 (by omega) (by omega)
  intro q' μ σ2 τ; have hμ0 : 0 ≤ μ := es fun m _ => d7 (dA n k m) (ef _); refine ⟨he1, ?_, ?_⟩
  · have hσ : σ2 = (range (n + 1)).sum (fun m => qp n k m * (dl M k m : ℝ) ^ 2) - μ ^ 2 := by
      simp only [σ2, show ∀ m, qp n k m * ((dl M k m : ℝ) - μ) ^ 2 =
        qp n k m * (dl M k m : ℝ) ^ 2 - 2 * μ * (qp n k m * (dl M k m : ℝ)) + μ ^ 2 * qp n k m
        from fun _ => by ring, el, eu, ← ed, hps]
      change _ - 2 * μ * μ + μ ^ 2 * 1 = _; ring
    have hid : σ2 - (k : ℝ) ^ 2 * u / (1 - u) ^ 2 =
        ((range (n + 1)).sum (fun m => qp n k m * (dl M k m : ℝ) ^ 2) -
          (k : ℝ) ^ 2 * u * (1 + u) / (1 - u) ^ 2) -
        (μ - (k : ℝ) * u / (1 - u)) * (μ + (k : ℝ) * u / (1 - u)) := by
      rw [hσ]; have : 1 - u ≠ 0 := h1u.ne'
      linarith [show (k : ℝ) ^ 2 * u * (1 + u) / (1 - u) ^ 2 - ((k : ℝ) * u / (1 - u)) ^ 2 =
        (k : ℝ) ^ 2 * u / (1 - u) ^ 2 by field_simp; ring]
    rw [hid]; refine dY (abs_sub _ _) ?_
    rw [fs, d6 (add_nonneg hμ0 (by positivity))]
    have hμu : μ ≤ 16 / ε := (huniv k hk).1; have hku : (k : ℝ) * u / (1 - u) ≤ μ + ε ^ 12 := by
      have := (gj.mp he1).1; dsimp only [μ, M] at this ⊢; linarith
    have he12 : ε ^ 12 ≤ 1 / ε := (eB hε.le (by linarith)).trans h1e
    have hs : μ + (k : ℝ) * u / (1 - u) ≤ 33 / ε := by
      linarith [show 16 / ε + (16 / ε + 1 / ε) = 33 / ε by ring]
    have : 34 * ε ^ 11 ≤ ε ^ 10 := by
      rw [show 34 * ε ^ 11 = (34 * ε) * ε ^ 10 by ring]
      exact e4 (by positivity) (by linarith)
    have hprod : |μ - (k : ℝ) * u / (1 - u)| * (μ + (k : ℝ) * u / (1 - u)) ≤
        ε ^ 12 * (33 / ε) := em he1 hs (add_nonneg hμ0 (by positivity)) (by positivity)
    linarith [
      show ε ^ 12 * (33 / ε) = 33 * ε ^ 11 by field_simp,
      eh hε.le (by linarith) (by omega : 11 ≤ 12)]
  · set τg := (k : ℝ) ^ 3 * u * (1 + u) / (1 - u) ^ 3
    have hG3 : (k : ℝ) ^ 3 * u * (1 + 4 * u + u ^ 2) / (1 - u) ^ 3 ≤ 6 * τg := by
      simp only [τg, ← gA]; refine d0 ?_ (by positivity)
      linarith [dW
        (show 1 + 4 * u + u ^ 2 ≤ 6 * (1 + u) by
          have hu2 : u ^ 2 ≤ 1 := eB hu0.le hu1.le
          linarith)
        (by positivity : 0 ≤ (k : ℝ) ^ 3 * u)]
    have hG1 : ((k : ℝ) * u / (1 - u)) ^ 3 ≤ τg := by
      simp only [τg, div_pow, f3]; refine d0 ?_ (by positivity)
      have hu3 : u ^ 3 ≤ u * (1 + u) :=
        (eh hu0.le hu1.le (by omega : 2 ≤ 3)).trans
          (by rw [gu, eO, ← sq]; exact le_add_of_nonneg_left hu0.le)
      rw [ez]; exact dW hu3 (eL (ef k) 3)
    have hμ3 : μ ^ 3 ≤ 4 * τg + 4 * ε ^ 12 := by
      have hμu : μ ≤ (k : ℝ) * u / (1 - u) + ε ^ 12 := by
        have := (gj.mp he1).2; dsimp only [μ, M] at this ⊢; linarith
      have h36 : (ε ^ 12) ^ 3 ≤ ε ^ 12 := by
        rw [← gs]; exact eh hε.le (by linarith) (by omega)
      refine (d4 hμ0 hμu 3).trans ((cY (by positivity) (by positivity)).trans ?_)
      have a1 := dW hG1 (by norm_num : (0 : ℝ) ≤ 4)
      have a2 := dW h36 (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    calc τ ≤ (range (n + 1)).sum (fun m => qp n k m * (4 * ((dl M k m : ℝ) ^ 3 + μ ^ 3))) :=
          ee fun m _ => dW
            (cZ (ef _) hμ0) (dA n k m)
      _ = 4 * (range (n + 1)).sum (fun m => qp n k m * (dl M k m : ℝ) ^ 3) + 4 * μ ^ 3 := by
          simp_rw [gu, el, ← gr, hps, ed]
          congr 1; · exact d5 rfl fun _ _ => by ring
          · ring
      _ ≤ 40 * τg + 20 * ε ^ 12 := by linarith [(gj.mp he3).2]
private lemma dL : ∀ᶠ n in atTop,
    let qv : ℕ → ℕ → ℕ → ℕ := fun n k m => dl (cutoffMult n) k m
    let rS : ℕ → ℕ := fun n => Nat.floor (dx n)
    let μf : ℕ → ℕ → ℝ := fun n k => (range (n + 1)).sum (fun m => qp n k m * (qv n k m : ℝ))
    let σ2f : ℕ → ℕ → ℝ := fun n k =>
      (range (n + 1)).sum (fun m => qp n k m * ((qv n k m : ℝ) - μf n k) ^ 2)
    let τf : ℕ → ℕ → ℝ := fun n k =>
      (range (n + 1)).sum (fun m => qp n k m * |(qv n k m : ℝ) - μf n k| ^ 3)
    let ε := saddleScale n; let k0r := 32 * ε ^ (-(1 / 4 : ℝ)) * (-log ε) + 3
    |(dp n).sum (σ2f n) - π ^ 2 / (3 * ε ^ 3)| ≤ k0r * (260 / ε ^ 2) + 3 * ε ^ 8 +
      6 / ε ^ 2 + 48 / ε ^ 3 * (((n + 1 : ℕ) : ℝ) * ε) ^ 2 * exp (-(n : ℝ) * ε) ∧
    |((n + rS n : ℕ) : ℝ) - (dp n).sum (μf n)| ≤ (-log ε) / ε + k0r * (18 / ε) + 3 * ε ^ 10 +
      4 / ε + 8 / ε ^ 2 * (((n + 1 : ℕ) : ℝ) * ε + 1) * exp (-(n : ℝ) * ε) ∧
    (dp n).sum (τf n) ≤ k0r * (32768 / ε ^ 3) + 40000 / ε ^ 4 + 60 * ε ^ 10 := by
  filter_upwards [d1 1000, c4, c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1024)),
    dF, dG.2.2, dI, dK] with
    n _ hε hεlt ⟨_, _, hn_ub, _⟩ ⟨hmu1, hmu_ub⟩ huniv hhi
  intro qv rS μf σ2f τf ε k0r; set q := exp (-ε); set I := dp n
  have hq0 : 0 < q := d3 _; have hq1 : q < 1 := d9.mpr (by linarith)
  set k0 := Nat.floor (32 * ε ^ (-(1 / 4 : ℝ)) * (-log ε)) + 2
  have hlnn : 0 ≤ -log ε := neg_nonneg.mpr (log_nonpos hε.le (by linarith))
  have hclo : ((I.filter (· ≤ k0)).card : ℝ) ≤ k0r := by
    have hcn : (I.filter (· ≤ k0)).card ≤ k0 + 1 := by
      simpa only [card_range] using card_le_card
        (show I.filter (· ≤ k0) ⊆ range (k0 + 1) from fun k hk =>
          d8.mpr (by have := (dZ.mp hk).2; omega))
    have hc : ((I.filter (· ≤ k0)).card : ℝ) ≤ (k0 : ℝ) + 1 := by exact_mod_cast hcn
    simp only [k0, k0r] at hc ⊢; push_cast at hc
    linarith [fA (show 0 ≤ 32 * ε ^ (-(1 / 4 : ℝ)) * (-log ε) by positivity)]
  have hchi : ((I.filter (fun k => ¬ k ≤ k0)).card : ℝ) ≤ 3 / ε ^ 2 := by
    have hcn : (I.filter (fun k => ¬ k ≤ k0)).card ≤ n :=
      dY (card_filter_le _ _) (by rw [fP]; omega)
    have hc : ((I.filter (fun k => ¬ k ≤ k0)).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcn
    have hn2 : (n : ℝ) ≤ 2 / ε ^ 2 := hn_ub; have h1d : (0 : ℝ) ≤ 1 / ε ^ 2 := by positivity
    linarith [show 2 / ε ^ 2 + 1 / ε ^ 2 = 3 / ε ^ 2 by ring]
  have hKε : 2 ≤ ((n + 1 : ℕ) : ℝ) * ε := by
    have : (2 : ℝ) ≤ π ^ 2 / (6 * ε) := (eH (by positivity)).mpr (by nlinarith [cX])
    push_cast; linarith [show (n : ℝ) * ε = π ^ 2 / (6 * ε) by
      dsimp only [ε]; rw [← c5 (by omega)]; field_simp]
  rcases bH hε (by linarith) (n + 1) hKε with ⟨hpm1, hpm2, hpm3⟩
  have hI1 : Icc 1 (n + 1) = insert 1 I := by
    ext k; simp only [d2, gl, I, dp]; omega
  rw [hI1, sum_insert (by simp [I, dp])] at hpm1 hpm2
  have hele : exp (-(((n + 1 : ℕ) : ℝ) * ε)) ≤ exp (-(n : ℝ) * ε) := ei.mpr (by push_cast; linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hd1 : |I.sum (σ2f n) - I.sum (fun k => (k : ℝ) ^ 2 * q ^ k / (1 - q ^ k) ^ 2)| ≤
        k0r * (260 / ε ^ 2) + 3 * ε ^ 8 := by
      rw [← eu]; refine dY (fK _ _) ?_
      rw [← fx I (· ≤ k0)]; refine eM ?_ ?_
      · refine dY (ee fun k hk => show _ ≤ 260 / ε ^ 2 by
          have hki := (dZ.mp hk).1; refine dY (abs_sub _ _) ?_
          rw [d6 (es fun m _ => d7 (dA n k m) (ew _)), d6 (by positivity)]
          have hu1 := (huniv k hki).2.1; have hu2 := (di hε k (by have := (d2.mp hki).1; omega)).2
          linarith [show 256 / ε ^ 2 + 1 / ε ^ 2 = 257 / ε ^ 2 by ring,
            d0 (by norm_num : (257 : ℝ) ≤ 260) (ew ε)]) ?_
        rw [fH, fi]; exact dX hclo (by positivity)
      · refine dY (ee fun k hk =>
          (hhi k (dZ.mp hk).1 (Nat.lt_of_not_le (dZ.mp hk).2)).2.1) ?_
        rw [fH, fi]
        linarith [dX hchi (by positivity : 0 ≤ ε ^ 10),
          show 3 / ε ^ 2 * ε ^ 10 = 3 * ε ^ 8 by field_simp]
    have hk1 := (di hε 1 le_rfl).2; simp only [fB] at hk1 hpm2
    have ht2 : 16 / ε ^ 3 * ((((n + 1 : ℕ) : ℝ) * ε) ^ 2 + 2) * exp (-(((n + 1 : ℕ) : ℝ) * ε)) ≤
        48 / ε ^ 3 * (((n + 1 : ℕ) : ℝ) * ε) ^ 2 * exp (-(n : ℝ) * ε) := by
      rw [show 48 / ε ^ 3 * (((n + 1 : ℕ) : ℝ) * ε) ^ 2 =
        16 / ε ^ 3 * (3 * (((n + 1 : ℕ) : ℝ) * ε) ^ 2) by ring]
      exact em (dW (by linarith [d4 (by norm_num) hKε 2]) (by positivity))
        hele (by positivity) (by positivity)
    rw [gj] at hpm2 hd1 ⊢
    have hq1nn : 0 ≤ 1 ^ 2 * exp (-ε) ^ 1 / (1 - exp (-ε) ^ 1) ^ 2 := by positivity
    have h56 : 1 / ε ^ 2 + 2 / ε ^ 2 = 3 / ε ^ 2 := by ring
    have h36 : 3 / saddleScale n ^ 2 ≤ 6 / saddleScale n ^ 2 := d0 (by norm_num) (by positivity)
    dsimp only [q, ε, k0r, I] at hd1 hk1 hpm2 hq1nn ht2 h56 ⊢
    simp only [one_pow, gN, eY, ← neg_mul] at hd1 hk1 hpm2 hq1nn ht2 ⊢
    have : 0 < 1 / saddleScale n ^ 2 := by positivity
    constructor <;> linarith
  · have hd1 : |I.sum (μf n) - I.sum (fun k => (k : ℝ) * q ^ k / (1 - q ^ k))| ≤
        k0r * (18 / ε) + 3 * ε ^ 10 := by
      rw [← eu]; refine dY (fK _ _) ?_
      rw [← fx I (· ≤ k0)]; refine eM ?_ ?_
      · refine dY (ee fun k hk => show _ ≤ 18 / ε by
          have hki := (dZ.mp hk).1; refine dY (abs_sub _ _) ?_
          have hqknn : 0 < 1 - q ^ k := eK.mpr (ex hq0.le hq1 (by have := (d2.mp hki).1; omega))
          rw [d6 (es fun m _ => d7 (dA n k m) (by positivity)), d6 (by positivity)]
          have hu1 := (huniv k hki).1; have hu2 := (di hε k (by have := (d2.mp hki).1; omega)).1
          linarith [show 16 / ε + 1 / ε = 17 / ε by ring,
            d0 (by norm_num : (17 : ℝ) ≤ 18) hε.le]) ?_
        rw [fH, fi]; exact dX hclo (by positivity)
      · refine dY (ee fun k hk =>
          (hhi k (dZ.mp hk).1 (Nat.lt_of_not_le (dZ.mp hk).2)).1) ?_
        rw [fH, fi]
        linarith [dX hchi (by positivity : 0 ≤ ε ^ 12),
          show 3 / ε ^ 2 * ε ^ 12 = 3 * ε ^ 10 by field_simp]
    rw [c5 (by omega)] at hpm1
    have hru : (rS n : ℝ) ≤ (-log ε) / ε := dY (fA (by linarith)) ((eH hε).mpr (by rwa [e9]))
    have hk1 := (di hε 1 le_rfl).1; simp only [fB] at hk1 hpm1
    have ht1 := dW hele (show 0 ≤ 8 / ε ^ 2 * (((n + 1 : ℕ) : ℝ) * ε + 1) by positivity)
    rw [Nat.cast_add]; rw [gj] at hpm1 hd1 ⊢
    have hq1p : 0 < 1 - exp (-ε) ^ 1 := by rw [gN]; linarith
    have hq1nn : 0 ≤ 1 * exp (-ε) ^ 1 / (1 - exp (-ε) ^ 1) := by positivity
    have h14 : 1 / ε + 2 / ε = 3 / ε := by ring
    have h34 : 3 / saddleScale n ≤ 4 / saddleScale n := d0 (by norm_num) (by positivity)
    have hrnn : 0 ≤ (rS n : ℝ) := ef _
    dsimp only [q, ε, k0r, I] at hd1 hk1 hpm1 hq1nn ht1 hru h14 ⊢
    simp only [gN, eY, ← neg_mul] at hd1 hk1 hpm1 hq1nn ht1 ⊢
    have : 0 < 1 / saddleScale n := by positivity
    constructor <;> linarith
  · rw [← fx I (· ≤ k0), add_assoc]; refine eM ?_ ?_
    · refine dY (ee fun k hk => show τf n k ≤ 32768 / ε ^ 3 from (huniv k (dZ.mp hk).1).2.2) ?_
      rw [fH, fi]; exact dX hclo (fh (by norm_num : (0 : ℝ) ≤ 32768) (eL hε.le 3))
    · refine dY (ee fun k hk =>
        (hhi k (dZ.mp hk).1 (Nat.lt_of_not_le (dZ.mp hk).2)).2.2) ?_
      rw [el, ← ed, fH, fi]; have hs : (I.filter (fun k => ¬ k ≤ k0)).sum
          (fun k => (k : ℝ) ^ 3 * q ^ k * (1 + q ^ k) / (1 - q ^ k) ^ 3) ≤ 1000 / ε ^ 4 :=
        dY (eT
          (fun k hk => by have := d2.mp (dZ.mp hk).1; exact d2.mpr ⟨by omega, this.2⟩)
          fun k hk _ => by
            have : 0 < 1 - q ^ k := eK.mpr (ex hq0.le hq1 (Nat.ne_of_gt (d2.mp hk).1))
            positivity) hpm3
      have h1 : ((I.filter fun k => ¬k ≤ k0).card : ℝ) * (20 * ε ^ 12) ≤ 60 * ε ^ 10 :=
        (dX hchi (by positivity)).trans
          (by rw [show 3 / ε ^ 2 * (20 * ε ^ 12) = 60 * ε ^ 10 by field_simp; ring])
      have h2 : 40 * (I.filter fun k => ¬k ≤ k0).sum
          (fun k => (k : ℝ) ^ 3 * q ^ k * (1 + q ^ k) / (1 - q ^ k) ^ 3) ≤ 40000 / ε ^ 4 :=
        (dW hs (by norm_num)).trans (by rw [show 40 * (1000 / ε ^ 4) = 40000 / ε ^ 4 by ring])
      dsimp only [ε, k0r] at h1 h2 ⊢; linarith [h1, h2]
private lemma dM :
    Tendsto (fun n : ℕ => saddleScale n ^ (-(3 / 2 : ℝ)) * dz n)
      atTop (nhds (sqrt 3 / (π * sqrt (2 * π)))) := by
  let qv : ℕ → ℕ → ℕ → ℕ := fun n k m => dl (cutoffMult n) k m
  let rS : ℕ → ℕ := fun n => Nat.floor (dx n)
  let μf : ℕ → ℕ → ℝ := fun n k => (range (n + 1)).sum (fun m => qp n k m * (qv n k m : ℝ))
  let σ2f : ℕ → ℕ → ℝ := fun n k =>
    (range (n + 1)).sum (fun m => qp n k m * ((qv n k m : ℝ) - μf n k) ^ 2)
  let τf : ℕ → ℕ → ℝ := fun n k =>
    (range (n + 1)).sum (fun m => qp n k m * |(qv n k m : ℝ) - μf n k| ^ 3)
  have hsp := dL
  have hrp_id : ∀ {x : ℝ}, 0 < x → ∀ a : ℝ, ∀ m : ℕ, x ^ a / x ^ m = x ^ (a - (m : ℝ)) :=
    fun {x} hx a m => by
      rw [sub_eq_add_neg, gX, ← eW x, ← gd hx.le, eZ hx]
  have hvar : Tendsto (fun n : ℕ => saddleScale n ^ 3 * (dp n).sum (σ2f n))
      atTop (nhds (π ^ 2 / 3)) := by
    rw [← gb]; refine eb ?_ (by
      simpa only [e6, eJ, ← neg_mul] using
        ((c8 (by norm_num : (0 : ℝ) < 3 / 4)).const_mul 8320).add
          ((c3.const_mul 789).add ((c6 2).const_mul 192)))
    filter_upwards [d1 10, c4, c3.eventually (gt_mem_nhds gE), hsp] with n _ hε hε1 ⟨hv, _, _⟩
    set ε := saddleScale n
    rw [fl, show ε ^ 3 * (dp n).sum (σ2f n) - π ^ 2 / 3 =
      ε ^ 3 * ((dp n).sum (σ2f n) - π ^ 2 / (3 * ε ^ 3)) by field_simp, fs, eR (by positivity)]
    have hm := dW hv (by positivity : 0 ≤ ε ^ 3)
    have hr : ε * ε ^ (-(1 / 4 : ℝ)) = ε ^ (3 / 4 : ℝ) := by
      calc ε * ε ^ (-(1 / 4 : ℝ)) = ε ^ (1 : ℝ) * ε ^ (-(1 / 4 : ℝ)) := by rw [rpow_one]
        _ = ε ^ (3 / 4 : ℝ) := by rw [← eZ hε]; norm_num
    have hn1 : (((n + 1 : ℕ) : ℝ) * ε) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := dY
      (d4 (by positivity) (dY (eo (by positivity) hε1.le)
        (show ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) by
          push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)])) 2)
      (by rw [show (2 * (n : ℝ)) ^ 2 = 4 * (n : ℝ) ^ 2 by ring])
    have he11 : ε ^ 11 ≤ ε := by simpa using eh hε.le hε1.le (by omega : 1 ≤ 11)
    have hexp : ε ^ 3 * ((32 * ε ^ (-(1 / 4 : ℝ)) * (-log ε) + 3) * (260 / ε ^ 2) + 3 * ε ^ 8 +
        6 / ε ^ 2 + 48 / ε ^ 3 * (((n + 1 : ℕ) : ℝ) * ε) ^ 2 * exp (-(n : ℝ) * ε)) =
        8320 * (ε ^ (3 / 4 : ℝ) * (-log ε)) + 786 * ε + 3 * ε ^ 11 +
        48 * (((n + 1 : ℕ) : ℝ) * ε) ^ 2 * exp (-(n : ℝ) * ε) := by
      rw [← hr]; field_simp; ring
    have hne' := dX hn1 (d3 (-(n : ℝ) * ε)).le
    rw [hexp] at hm; exact hm.trans (by dsimp only [ε] at he11 hne' ⊢; linarith)
  have hmean : Tendsto (fun n : ℕ => saddleScale n ^ (13 / 10 : ℝ) *
      |((n + rS n : ℕ) : ℝ) - (dp n).sum (μf n)|) atTop (nhds 0) := by
    refine eb ?_ (by
      simpa only [e6, eJ, ← neg_mul] using
        ((c8 (by norm_num : (0 : ℝ) < 3 / 10)).add
          ((c8 (by norm_num : (0 : ℝ) < 1 / 20)).const_mul 576)).add
        (((c7 (by norm_num : (0 : ℝ) < 3 / 10)).const_mul 61).add ((c6 2).const_mul 24)))
    filter_upwards [d1 10, c4, c3.eventually (gt_mem_nhds gE), dF, hsp] with n _ hε hε1 ⟨_, hnε, _,
        _⟩ ⟨_, hm, _⟩
    set ε := saddleScale n; rw [ey (by positivity)]
    have hb : ε ^ (13 / 10 : ℝ) / ε = ε ^ (3 / 10 : ℝ) := by
      simpa [show (13 / 10 : ℝ) - 1 = 3 / 10 by norm_num] using hrp_id hε (13 / 10) 1
    have ha : ε ^ (13 / 10 : ℝ) * ε ^ (-(1 / 4 : ℝ)) / ε = ε ^ (1 / 20 : ℝ) := by
      have h0 := hrp_id hε (13 / 10 + -(1 / 4)) 1
      rw [gN, show (13 / 10 : ℝ) + -(1 / 4) - (1 : ℕ) = 1 / 20 by norm_num] at h0
      rwa [← eZ hε]
    have hc : 3 * ε ^ 10 ≤ 3 / ε := dY (by linarith [eB hε.le hε1.le (n := 10)] : _ ≤ (3 : ℝ))
      ((eH hε).mpr (by linarith))
    have hd : ε ^ (13 / 10 : ℝ) * (8 / ε ^ 2) * (((n + 1 : ℕ) : ℝ) * ε + 1) ≤ 24 * (n : ℝ) ^ 2 := by
      have h1 : ε ^ (13 / 10 : ℝ) / ε ^ 2 ≤ (n : ℝ) := by
        rw [hrp_id hε (13 / 10) 2]
        refine dY (fc hε hε1.le (by push_cast; norm_num : -(1 : ℝ) ≤ 13 / 10 - ((2 : ℕ) : ℝ))) ?_
        rw [gw, fg]; exact (fd hε).mpr hnε
      have h2 : ((n + 1 : ℕ) : ℝ) * ε + 1 ≤ 3 * (n : ℝ) := by
        push_cast; linarith [eo (show 0 ≤ (n : ℝ) + 1 by positivity) hε1.le,
          show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]
      calc _ = 8 * (ε ^ (13 / 10 : ℝ) / ε ^ 2) * (((n + 1 : ℕ) : ℝ) * ε + 1) := by ring
        _ ≤ (8 * (n : ℝ)) * (3 * (n : ℝ)) :=
            em (by linarith) h2 (by positivity) (by positivity)
        _ = 24 * (n : ℝ) ^ 2 := by ring
    have hmul := dW (dY hm (show _ ≤ (-log ε) / ε +
      (32 * ε ^ (-(1 / 4 : ℝ)) * (-log ε) + 3) * (18 / ε) + 7 / ε +
      8 / ε ^ 2 * (((n + 1 : ℕ) : ℝ) * ε + 1) * exp (-(n : ℝ) * ε) by
        linarith [show 3 / ε + 4 / ε = 7 / ε by ring]))
      (gU hε.le (13 / 10))
    have hexp : ε ^ (13 / 10 : ℝ) * ((-log ε) / ε +
        (32 * ε ^ (-(1 / 4 : ℝ)) * (-log ε) + 3) * (18 / ε) + 7 / ε) =
        ε ^ (3 / 10 : ℝ) * (-log ε) + 576 * (ε ^ (1 / 20 : ℝ) * (-log ε)) +
        61 * ε ^ (3 / 10 : ℝ) := by rw [← hb, ← ha]; ring
    have hde := dX hd (d3 (-(n : ℝ) * ε)).le; rw [gu, hexp, ← ez] at hmul
    exact hmul.trans (by dsimp only [ε] at hde ⊢; linarith)
  have hthird : Tendsto (fun n : ℕ => saddleScale n ^ (41 / 10 : ℝ) * (dp n).sum (τf n))
      atTop (nhds 0) := by
    refine eb ?_ (by
      simpa using ((c8 (by norm_num : (0 : ℝ) < 17 / 20)).const_mul 1048576).add
        ((c7 (by norm_num : (0 : ℝ) < 1 / 10)).const_mul 140000))
    filter_upwards [c4, c3.eventually (gt_mem_nhds gE), hsp] with n hε hε1 ⟨_, _, ht⟩
    set ε := saddleScale n
    rw [ey (d7 (gU hε.le _) (es fun k _ => es fun m _ => d7 (dA n k m) (by positivity)))]
    have ha : ε ^ (41 / 10 : ℝ) * ε ^ (-(1 / 4 : ℝ)) / ε ^ 3 = ε ^ (17 / 20 : ℝ) := by
      rw [← eZ hε, hrp_id hε _ 3]; norm_num
    have hc : ε ^ (41 / 10 : ℝ) / ε ^ 4 = ε ^ (1 / 10 : ℝ) := by rw [hrp_id hε _ 4]; norm_num
    have hb : ε ^ (41 / 10 : ℝ) / ε ^ 3 ≤ ε ^ (1 / 10 : ℝ) := by
      rw [hrp_id hε _ 3]; exact fc hε hε1.le (by norm_num)
    have hd : 60 * ε ^ 10 ≤ 60 / ε ^ 4 := dY
      (by linarith [eB hε.le hε1.le (n := 10)] : _ ≤ (60 : ℝ))
      ((eH (by positivity)).mpr (by linarith [eB hε.le hε1.le (n := 4)]))
    have hmul := dW (dY ht (show _ ≤
      (32 * ε ^ (-(1 / 4 : ℝ)) * (-log ε) + 3) * (32768 / ε ^ 3) + 40060 / ε ^ 4 by
        linarith [show 40000 / ε ^ 4 + 60 / ε ^ 4 = 40060 / ε ^ 4 by ring]))
      (gU hε.le (41 / 10))
    have hexp : ε ^ (41 / 10 : ℝ) * ((32 * ε ^ (-(1 / 4 : ℝ)) * (-log ε) + 3) * (32768 / ε ^ 3) +
        40060 / ε ^ 4) = 1048576 * (ε ^ (17 / 20 : ℝ) * (-log ε)) +
        98304 * (ε ^ (41 / 10 : ℝ) / ε ^ 3) + 40060 * ε ^ (1 / 10 : ℝ) := by
      rw [← ha, ← hc]; ring
    rw [hexp] at hmul; dsimp only [Function.comp_apply, ε] at hmul hb ⊢
    have h01 : 0 ≤ saddleScale n ^ (1 / 10 : ℝ) := gU hε.le _; linarith
  refine (cW dp id qp qv (fun n => n + rS n) (ff fun n k _ m _ => dA n k m)
    (by filter_upwards [dF] with n h k hk; exact (h.2.2.2 k hk).2.1)
    hvar hmean hthird (exp (-21) / 4) (by positivity) ?_).congr fun n => by
      dsimp only [id_eq, qv, rS]
      rw [df (dp n) n (n + Nat.floor (dx n)) (qp n) (fun k m => dl (cutoffMult n) k m)]
      rfl
  filter_upwards [d1 1000, c4,
    c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256)), dF] with
    n _ hε hεlt ⟨_, _, _, hzb⟩
  rcases dh (by omega) hε hεlt with ⟨hK4, h20K, hkw⟩
  have hM1 : 1 ≤ cutoffMult n := fG (mod_cast eU hε (by linarith) (by norm_num))
  have hSI : Icc (2 * (Nat.floor (1 / saddleScale n) + 1)) (20 * (Nat.floor (1 / saddleScale n) +
    1)) ⊆ dp n :=
    fun k hk => by rcases d2.mp hk with ⟨a, b⟩; exact d2.mpr ⟨by omega, by omega⟩
  refine ⟨by simp; omega, hSI, fun k hk => ?_⟩
  rcases hkw k hk with ⟨hlo, hhi⟩; have hk1 : 1 ≤ k := by have := (d2.mp hk).1; omega
  have hq1_le : exp (-saddleScale n) ^ (k - 1) ≤ 1 / 2 := dY (by
    rw [← ea]; refine ei.mpr ?_
    have : ((k - 1 : ℕ) : ℝ) * -saddleScale n = -((k : ℝ) * saddleScale n - saddleScale n) := by
      rw [f8 hk1]; ring
    linarith) c9
  have hqk_le : exp (-saddleScale n) ^ k ≤ 1 / 2 := dY
    (eh (d3 _).le (d9.mpr (by linarith)).le (by omega)) hq1_le
  have hZub : tZ n k ≤ 4 := dY (hzb k (hSI hk)).2.2.2.1 (by
    simp only [partPartitionFn]
    linarith [(fd (by linarith : 0 < 1 - exp (-saddleScale n) ^ k)).mpr
        (by linarith [fU (d3 (-saddleScale n)) (k * (cutoffMult n + 1))] :
          1 - exp (-saddleScale n) ^ (k * (cutoffMult n + 1)) ≤ 2 * (1 - exp (-saddleScale n) ^ k)),
      (fd (by linarith : 0 < 1 - exp (-saddleScale n) ^ (k - 1))).mpr
        (show exp (-saddleScale n) ^ ((k - 1) * (cutoffMult n + 1)) ≤
          2 * (1 - exp (-saddleScale n) ^ (k - 1)) by
            have hle1 : exp (-saddleScale n) ^ ((k - 1) * (cutoffMult n + 1)) ≤ 1 :=
              eB (d3 _).le (d9.mpr (by linarith)).le
            linarith)])
  have hZi : 1 / 4 ≤ (tZ n k)⁻¹ :=
    by rw [one_div]; exact inv_anti₀ (by linarith [(hzb k (hSI hk)).1]) hZub
  refine ⟨by simp [qv, dl], by simp [qv, dl, hM1],
    by simp only [qp, dl, if_pos (fe _), eJ, pow_zero, eO]
       linarith [e5.mpr (by norm_num : (-21 : ℝ) ≤ 0)], ?_⟩
  simp only [qp, dl, if_pos hM1, eO]
  calc exp (-21) / 4 = (1 / 4) * exp (-21) := by ring
    _ ≤ _ := em hZi (by rw [← ea]; exact ei.mpr (by linarith))
        (d3 _).le (by linarith)
private lemma dN :
    (∀ᶠ n in atTop, (dq n).sum (fun g => dt n g *
      exp (2 * saddleScale n * ((dv n g : ℝ) - dx n))) ≤ 3) ∧
    Tendsto (fun n : ℕ => (dq n).sum (fun g =>
      if saddleScale n ^ (-(15 / 16 : ℝ)) < |(dv n g : ℝ) - dx n| then dt n g else 0))
      atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => (dq n).sum (fun g => if dw n g ≠ 0 then dt n g else 0))
      atTop (nhds 0) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [d1 1000, c4, c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256)),
      (c8 (by norm_num : (0 : ℝ) < 1 / 4)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      dF, dG.2.2] with n _ hε hεlt hrlog ⟨hMn, _, _, hzb⟩ ⟨_, hmu_ub⟩
    set ε := saddleScale n; set M := cutoffMult n; set S := Icc 2 M
    have hM1 : 1 ≤ M := fG (mod_cast eU hε (by linarith) (by norm_num))
    let πm : ℕ → ℝ := fun m => 1 - (dp n).prod (fun k => 1 - qp n k m)
    let pf : ℕ → ℕ → ℝ := fun i m => if i < n then qp n (i + 2) m else 0
    let u : ℕ → ℝ := fun m => exp (2 * ε * (m : ℝ)) - 1
    have hu : ∀ m ∈ S, 0 ≤ u m := fun _ _ => eE.mpr (one_le_exp (by positivity))
    have hna := cD n pf (fun i hi m _ => by simp only [pf, if_pos hi]; exact dA _ _ _)
      (fun i hi => by
        simp only [pf, if_pos hi, ← (hzb (i + 2) (d2.mpr ⟨by omega, by omega⟩)).2.1]
        exact eT
          (fun m hm => d8.mpr (by have := d8.mp hm; omega)) fun _ _ _ =>
            dA _ _ _)
      S (fun m hm => (d2.mp hm).2) u hu
    set Ωf : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n => range (M + 2)
    let proj : (dp n → ℕ) → (Fin n → ℕ) := fun g i =>
      let v := g ⟨i.1 + 2, d2.mpr ⟨by omega, by omega⟩⟩; if v ≤ M then v else M + 1
    have hcol : (dq n).sum (fun g => dt n g * S.prod (fun m => if ∃ k, g k = m then 1 +
      u m else 1)) = Ωf.sum (fun f => (univ.prod fun i : Fin n =>
          if f i ≤ M then pf i.1 (f i) else 1 - (range (M + 1)).sum (pf i.1)) *
          S.prod (fun m => if ∃ i, f i = m then 1 + u m else 1)) := by
      rw [← sum_fiberwise_of_maps_to (g := proj) (t := Ωf) fun _ _ =>
        ep.mpr fun _ => d8.mpr (by simp only [proj]; split_ifs <;> omega)]
      refine d5 rfl fun f hf => ?_
      have hex : ∀ g, proj g = f → ∀ m ∈ S, (∃ k, g k = m) ↔ (∃ i, f i = m) := fun g hgf m hm => by
        have hmM := (d2.mp hm).2; subst hgf; refine ⟨?_, ?_⟩
        · rintro ⟨⟨k, hk⟩, rfl⟩; have := d2.mp hk
          exact ⟨⟨k - 2, by omega⟩, by simp only [proj, show k - 2 + 2 = k by omega, if_pos hmM]⟩
        · rintro ⟨i, hi⟩; simp only [proj] at hi; split_ifs at hi
          · exact ⟨⟨i.1 + 2, d2.mpr ⟨by omega, by omega⟩⟩, hi⟩
          · omega
      rw [d5 rfl fun g hg => show dt n g * _ = dt n g *
          S.prod (fun m => if ∃ i, f i = m then 1 + u m else 1) from
        congr_arg _ (fF rfl fun m hm => if_congr (hex g (dZ.mp hg).2 m hm) rfl rfl),
        ← gr]; congr 1
      let fib : dp n → Finset ℕ := fun k =>
        let fv := f ⟨k.1 - 2, by have := d2.mp k.2; omega⟩; if fv ≤ M then {fv} else Icc (M + 1) n
      have hfe : (dq n).filter (fun g => proj g = f) = Fintype.piFinset fib := by
        ext g; simp only [dZ, dq, ep, fib, proj]; refine ⟨?_, ?_⟩
        · rintro ⟨hgn, rfl⟩ ⟨k, hk⟩; have := d2.mp hk; have := d8.mp (hgn ⟨k, hk⟩)
          simp only [show k - 2 + 2 = k by omega]
          by_cases h : g ⟨k, hk⟩ ≤ M
          · simp [h]
          · simp [h, show ¬ M + 1 ≤ M by omega]; omega
        · intro hg; refine ⟨fun k => d8.mpr (by
            specialize hg k; split_ifs at hg
            · rw [fw.mp hg]; omega
            · have := (d2.mp hg).2; omega), funext fun i => ?_⟩
          have hgi := hg ⟨i.1 + 2, d2.mpr ⟨by omega, by omega⟩⟩
          rw [show (⟨i.1 + 2 - 2, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at hgi
          have := d8.mp (ep.mp hf i); split_ifs at hgi with h
          · rw [fw.mp hgi, if_pos h]
          · have := (d2.mp hgi).1; rw [if_neg (by omega)]; omega
      rw [hfe]; dsimp only [dt]
      change (Fintype.piFinset fib).sum (fun g => Finset.univ.prod fun k : dp n =>
        qp n k.1 (g k)) = _
      rw [← prod_univ_sum]; change (dp n).attach.prod (fun k => (fib k).sum fun r => qp n k.1 r) = _
      exact prod_bij (fun (k : dp n) _ => (⟨k.1 - 2, by have := d2.mp k.2; omega⟩ : Fin n))
        (fun _ _ => gp _)
        (fun a _ b _ h => Subtype.ext (by
          have := d2.mp a.2; have := d2.mp b.2; have :=
            congr_arg Fin.val h; dsimp at this; omega))
        (fun i _ => ⟨⟨i.1 + 2, d2.mpr ⟨by omega, by omega⟩⟩, eG _ _, Fin.ext (by dsimp; omega)⟩)
        fun ⟨k, hk⟩ _ => by
          have := d2.mp hk; set i : Fin n := ⟨k - 2, by omega⟩
          simp only [fib, pf, if_pos i.2, show i.1 + 2 = k by dsimp [i]; omega]
          change (if f i ≤ M then {f i} else Icc (M + 1) n).sum (qp n k) = _; by_cases hfi : f i ≤ M
          · simp [hfi]
          · rw [if_neg hfi, if_neg hfi]
            have hs := (hzb k hk).2.1
            rw [show range (n + 1) = range (M + 1) ∪ Icc (M + 1) n by
              ext m; simp only [d8, mem_union, d2]; omega,
              sum_union (disjoint_left.mpr fun _ a b => by
                have := d8.mp a; have := d2.mp b; omega)] at hs; linarith
    have hpe : ∀ m ∈ S, (range n).prod (fun i => 1 - pf i m) = (dp n).prod (fun k => 1 -
      qp n k m) :=
      fun m _ => prod_bij (fun i _ => i + 2)
        (fun i hi => d2.mpr ⟨by omega, by have := d8.mp hi; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨k - 2, d8.mpr (by have := d2.mp hk; omega), by have := (d2.mp hk).1; omega⟩)
        fun i hi => by simp [pf, mem_range.mp hi]
    have hIcc : Icc 1 M = insert 1 S := by ext m; simp only [d2, gl, S]; omega
    have hπ0 : ∀ m ∈ S, 0 ≤ πm m := fun m hm => eE.mpr (gV (fun k hk => by
      have h1 : qp n k m ≤ (range (n + 1)).sum (qp n k) := gS (fun r _ => dA n k r)
          (d8.mpr (by have := (d2.mp hm).2; omega))
      have h2 : (range (n + 1)).sum (qp n k) = 1 := (hzb k hk).2.1
      linarith) fun k _ => by linarith [dA n k m])
    have h1 : (dq n).sum (fun g => dt n g * exp (2 * ε * ((dv n g : ℝ) - dx n))) ≤
        exp (-(2 * ε * S.sum (fun m => (m : ℝ) * πm m))) * S.prod (fun m => 1 + u m * πm m) := by
      refine dY (show _ ≤ exp (-(2 * ε * S.sum (fun m => (m : ℝ) * πm m))) *
          (dq n).sum (fun g => dt n g * S.prod (fun m => if ∃ k, g k = m then 1 +
            u m else 1)) by
        rw [ed]; refine ee fun g _ => ?_
        rw [mul_left_comm]; refine dW ?_ (dB n g)
        rw [show S.prod (fun m => if ∃ k, g k = m then 1 + u m else 1) =
          exp (2 * ε * ((S.sum (fun m => if ∃ k : dp n, g k = m then m else 0) : ℕ) : ℝ)) by
            rw [gz, ed, exp_sum]; exact fF rfl fun _ _ => by split_ifs <;> simp [u],
          ← eP]; refine ei.mpr ?_
        simp only [dv, M, hIcc, sum_insert (show (1 : ℕ) ∉ S by simp [S]), Nat.cast_add, dx, πm, S]
        have h01 : ((if ∃ k : dp n, g k = 1 then 1 else 0 : ℕ) : ℝ) ≤ 1 := by split_ifs <;> norm_num
        linarith [dW h01 hε.le]) ?_
      refine dW ?_ (d3 _).le
      rw [hcol]; exact dY hna (gh (fF rfl fun m hm => by simp only [πm, hpe m hm]))
    have hεM : ε * (M : ℝ) ≤ ε ^ (1 / 4 : ℝ) := by
      calc ε * (M : ℝ) ≤ ε ^ (1 : ℝ) * ε ^ (-(3 / 4 : ℝ)) := by
            rw [rpow_one]; exact dW (fA (by positivity)) hε.le
        _ = ε ^ (1 / 4 : ℝ) := by rw [← eZ hε]; norm_num
    have hε14 : ε ^ (1 / 4 : ℝ) ≤ 1 / 4 := dY (rpow_le_rpow hε.le hεlt.le (by norm_num))
      (by rw [show (1 / 256 : ℝ) = (1 / 4 : ℝ) ^ (4 : ℕ) by norm_num, ← eW,
            ← fC (by norm_num)]; norm_num)
    have hsum : S.sum (fun m => u m * πm m) - 2 * ε * S.sum (fun m => (m : ℝ) * πm m) ≤ 1 := by
      rw [ed, ← eu]
      calc _ ≤ S.sum (fun m => 4 * ε ^ 2 * (M : ℝ) * ((m : ℝ) * πm m)) := ee fun m hm => by
              have hmM : (m : ℝ) ≤ (M : ℝ) := eA.mpr (d2.mp hm).2
              have := db (by positivity : 0 ≤ 2 * ε * (m : ℝ)) (by linarith [dW hmM hε.le])
              have hsq : (2 * ε * (m : ℝ)) ^ 2 ≤ 4 * ε ^ 2 * (M : ℝ) * (m : ℝ) := by
                rw [show (2 * ε * (m : ℝ)) ^ 2 = 4 * ε ^ 2 * (m : ℝ) * (m : ℝ) by ring]
                exact dX (dW hmM (by positivity)) (by
                  positivity)
              rw [show u m * πm m - 2 * ε * ((m : ℝ) * πm m) = (u m - 2 * ε * (m : ℝ)) *
                πm m by ring, ← ez]
              exact dX (by simp only [u]; linarith) (hπ0 m hm)
        _ ≤ 4 * ((ε * (M : ℝ)) * (ε * dx n)) := by
            rw [← ed, show 4 * ((ε * (M : ℝ)) * (ε * dx n)) = 4 * ε ^ 2 * (M : ℝ) * dx n by ring]
            exact dW (by simp only [dx, πm, S, M]; linarith) (by positivity)
        _ ≤ 1 := by
            linarith [em hεM hmu_ub (d7 hε.le (by
              simp only [dx]
              linarith [es fun m hm => d7 (ef m) (hπ0 m hm)]))
              (by positivity)]
    refine dY h1 (dY (dW (show _ ≤ exp (S.sum fun m => u m *
      πm m) by
      rw [exp_sum]
      exact pLP (fun m hm => by have := hu m hm; have := hπ0 m hm; positivity)
        fun m _ => by linarith [eg (u m * πm m)]) (d3 _).le) ?_)
    rw [← eP, show -(2 * ε * S.sum fun m => (m : ℝ) * πm m) + S.sum (fun m => u m * πm m) =
      S.sum (fun m => u m * πm m) - 2 * ε * S.sum (fun m => (m : ℝ) * πm m) by ring]
    exact dY (ei.mpr hsum) (dY exp_one_lt_d9.le (by norm_num))
  · refine eb ?_ (by simpa only [eJ] using (c8 (by norm_num : (0 : ℝ) < 1 / 8)).const_mul 4)
    filter_upwards [d1 1000, c4, c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)),
      dF, dG.2.2] with n _ hε hεlt ⟨hMn, _, _, hzb⟩ ⟨hmu1, hmu_ub⟩
    set ε := saddleScale n; set M := cutoffMult n; set S := Icc 2 M
    have hws : (dq n).sum (dt n) = 1 := by
      simpa using (dC n fun _ _ => 1).trans (prod_eq_one fun k hk =>
        by simpa using (hzb k hk).2.1)
    rw [ey (es fun g _ => by split_ifs; exacts [dB n g, le_rfl])]
    let ind : (dp n → ℕ) → ℕ → ℝ := fun g m => if ∃ k, g k = m then 1 else 0
    let πm : ℕ → ℝ := fun m => 1 - (dp n).prod (fun k => 1 - qp n k m)
    have habs : ∀ m ∈ S, (dq n).sum (fun g => dt n g * (1 - ind g m)) = 1 - πm m :=
      fun m hm => by
      have hmM := (d2.mp hm).2
      rw [d5 rfl fun g _ => show dt n g * (1 - ind g m) =
          dt n g * (dp n).attach.prod (fun k => if g k = m then (0 : ℝ) else 1) by
        congr 1; by_cases h : ∃ k, g k = m
        · rcases h with ⟨k0, hk0⟩
          have h0 : (dp n).attach.prod (fun k => if g k = m then (0 : ℝ) else 1) = 0 :=
            prod_eq_zero (eG _ k0) (by simp [hk0])
          simp [ind, show ∃ k, g k = m from ⟨k0, hk0⟩, h0]
        · have h1 : ∀ k : dp n, g k ≠ m := fun k hk => h ⟨k, hk⟩
          simp [ind, h1]]
      rw [dC n (fun _ r => if r = m then (0 : ℝ) else 1)]
      simp only [πm, sub_sub_cancel]; refine fF rfl fun k hk => ?_
      have hs := (hzb k hk).2.1; rw [← fS _ _ (d8.mpr (by omega : m < n + 1))] at hs ⊢
      simp only [if_true, eJ, gH]
      rw [d5 rfl fun r hr => show qp n k r * (if r = m then 0 else 1) = qp n k r by
        rw [if_neg (ne_of_mem_erase hr), eO]]; linarith
    have hpair : ∀ m1 ∈ S, ∀ m2 ∈ S, m1 ≠ m2 →
        (dq n).sum (fun g => dt n g * ((ind g m1 - πm m1) * (ind g m2 - πm m2))) ≤ 0 :=
      fun m1 hm1 m2 hm2 hne => by
        have hlin : (dq n).sum (fun g => dt n g * ((ind g m1 - πm m1) * (ind g m2 - πm m2))) =
            (dq n).sum (fun g => dt n g * ((1 - ind g m1) * (1 - ind g m2))) -
              (1 - πm m1) * (1 - πm m2) := by
          simp only [show ∀ g, dt n g * ((ind g m1 - πm m1) * (ind g m2 - πm m2)) =
            dt n g * ((1 - ind g m1) * (1 - ind g m2)) - (1 - πm m2) * (dt n g * (1 - ind g m1)) -
              (1 - πm m1) * (dt n g * (1 - ind g m2)) + (1 - πm m1) * (1 - πm m2) * dt n g
            from fun _ => by ring, el, eu, ← ed,
            habs m1 hm1, habs m2 hm2, hws]; ring
        rw [hlin, sub_nonpos, d5 rfl fun g _ => show dt n g * ((1 - ind g m1) * (1 - ind g m2)) =
            dt n g * (dp n).attach.prod (fun k => if g k = m1 ∨ g k =
              m2 then (0 : ℝ) else 1) by
          congr 1; by_cases ha : ∃ k, g k = m1
          · rcases ha with ⟨k0, hk0⟩
            have h0 : (dp n).attach.prod (fun k => if g k = m1 ∨ g k = m2 then (0 : ℝ) else 1) =
              0 :=
              prod_eq_zero (eG _ k0) (by simp [hk0])
            simp [ind, show ∃ k, g k = m1 from ⟨k0, hk0⟩, h0]
          · by_cases hb : ∃ k, g k = m2
            · rcases hb with ⟨k0, hk0⟩
              have h0 : (dp n).attach.prod (fun k => if g k = m1 ∨ g k =
                m2 then (0 : ℝ) else 1) = 0 :=
                prod_eq_zero (eG _ k0) (by simp [hk0])
              simp [ind, show ∃ k, g k = m2 from ⟨k0, hk0⟩, h0]
            · have h1 : ∀ k : dp n, ¬(g k = m1 ∨ g k = m2) :=
                fun k h => h.elim (fun e => ha ⟨k, e⟩) (fun e => hb ⟨k, e⟩)
              simp [ind, ha, hb, h1]]
        rw [dC n (fun _ r => if r = m1 ∨ r = m2 then (0 : ℝ) else 1)]
        have h12 : (dp n).prod (fun k => (range (n + 1)).sum
            (fun r => qp n k r * if r = m1 ∨ r = m2 then 0 else 1)) =
            (dp n).prod (fun k => 1 - qp n k m1 - qp n k m2) := fF rfl fun k hk => by
          have hr1 : m1 ∈ range (n + 1) := d8.mpr (by have := (d2.mp hm1).2; omega)
          have hr2 : m2 ∈ (range (n + 1)).erase m1 :=
            mem_erase.mpr ⟨hne.symm, d8.mpr (by have := (d2.mp hm2).2; omega)⟩
          have hs := (hzb k hk).2.1; rw [← fS _ _ hr1, ← fS _ _ hr2] at hs ⊢
          simp only [true_or, or_true, if_true, eJ, gH]
          rw [d5 rfl fun r hr => show qp n k r * (if r = m1 ∨ r = m2 then 0 else 1) =
            qp n k r by rw [if_neg (by rintro (rfl | rfl)
                                       · exact ne_of_mem_erase (mem_of_mem_erase hr) rfl
                                       · exact ne_of_mem_erase hr rfl), eO]]; linarith
        have hri : ∀ f : ℕ → ℝ, (dp n).prod f = (univ : Finset (Fin n)).prod (fun i => f (i.1 +
          2)) :=
          fun f => (prod_bij (fun (i : Fin n) _ => i.1 + 2) (fun _ _ => d2.mpr ⟨by omega, by omega⟩)
            (fun _ _ _ _ h => Fin.ext (by omega))
            (fun k hk => ⟨⟨k - 2, by have := d2.mp hk; omega⟩, gp _, gc (d2.mp hk).1⟩)
            fun _ _ => rfl).symm
        rw [h12]; simp only [πm, sub_sub_cancel]
        rw [hri, hri (fun k => 1 - qp n k m1), hri (fun k => 1 - qp n k m2)]
        exact cE (fun i => qp n (i.1 + 2) m1) (fun i => qp n (i.1 + 2) m2)
          (fun _ => dA _ _ _) (fun _ => dA _ _ _) fun i => by
            rw [← (hzb (i.1 + 2) (d2.mpr ⟨by omega, by omega⟩)).2.1, ← sum_pair hne]
            exact eT (fun r hr => by
              simp only [gl, fw] at hr; rcases hr with rfl | rfl <;> refine d8.mpr ?_
              · have := (d2.mp hm1).2; omega
              · have := (d2.mp hm2).2; omega) fun _ _ _ => dA _ _ _
    let R2 : (dp n → ℕ) → ℝ := fun g => S.sum (fun m => (m : ℝ) * ind g m)
    set μ2 := S.sum (fun m => (m : ℝ) * πm m)
    have hvar : (dq n).sum (fun g => dt n g * (R2 g - μ2) ^ 2) ≤ (M : ℝ) * dx n := by
      simp_rw [show ∀ g, dt n g * (R2 g - μ2) ^ 2 = S.sum (fun m1 => S.sum (fun m2 =>
        (m1 : ℝ) * (m2 : ℝ) * (dt n g * ((ind g m1 - πm m1) * (ind g m2 -
          πm m2))))) from fun g => by
          rw [show R2 g - μ2 = S.sum (fun m => (m : ℝ) * (ind g m - πm m)) by
            simp only [R2, μ2, ← eu, go], sq, sum_mul_sum, ed]
          exact d5 rfl fun _ _ => by rw [ed]; exact d5 rfl fun _ _ => by ring]
      have hsw : (dq n).sum (fun g => S.sum fun m1 => S.sum fun m2 =>
          (m1 : ℝ) * (m2 : ℝ) * (dt n g * ((ind g m1 - πm m1) * (ind g m2 - πm m2)))) =
          S.sum (fun m1 => S.sum fun m2 => (m1 : ℝ) * (m2 : ℝ) *
            (dq n).sum (fun g => dt n g * ((ind g m1 - πm m1) * (ind g m2 - πm m2)))) := by
        rw [sum_comm]; refine d5 rfl fun m1 _ => ?_
        rw [sum_comm]; exact d5 rfl fun m2 _ => (ed _ _ _).symm
      rw [hsw]
      calc _ ≤ S.sum (fun m => (m : ℝ) * (m : ℝ) * πm m) := ee fun m hm => by
              rw [← fS _ _ hm]
              have hd : (dq n).sum (fun g => dt n g * ((ind g m - πm m) * (ind g m - πm m))) ≤
                πm m := by
                have hem : (dq n).sum (fun g => dt n g * ind g m) = πm m := by
                  linarith [habs m hm, hws, show (dq n).sum (fun g => dt n g * (1 - ind g m)) =
                    (dq n).sum (dt n) - (dq n).sum (fun g => dt n g * ind g m) by
                    rw [← eu]; exact d5 rfl fun _ _ => by ring]
                have h2 : ∀ g, ind g m * ind g m = ind g m := fun _ =>
                  by simp only [ind]; split_ifs <;> norm_num
                simp only [show ∀ g, dt n g * ((ind g m - πm m) * (ind g m - πm m)) =
                  (1 - 2 * πm m) * (dt n g * ind g m) + πm m ^ 2 * dt n g from fun g => by
                    calc _ = dt n g * (ind g m * ind g m) - 2 * πm m * (dt n g * ind g m) +
                          πm m ^ 2 * dt n g := by ring
                      _ = _ := by rw [h2]; ring, el, ← ed, hem, hws]
                linarith [ew (πm m)]
              have hd' := dW hd (by positivity : 0 ≤ (m : ℝ) * (m : ℝ))
              have hs' : (S.erase m).sum (fun m2 => (m : ℝ) * (m2 : ℝ) *
                  (dq n).sum (fun g => dt n g * ((ind g m - πm m) * (ind g m2 - πm m2)))) ≤ 0 :=
                sum_nonpos fun m2 hm2 => gJ (by positivity)
                  (hpair m hm m2 (mem_of_mem_erase hm2) (ne_of_mem_erase hm2).symm)
              linarith
        _ ≤ S.sum (fun m => (M : ℝ) * ((m : ℝ) * πm m)) := ee fun m hm => by
            have hπ0 : 0 ≤ πm m := by
              linarith [habs m hm, hws, ee fun g (_ : g ∈ dq n) =>
                eo (dB n g) (show 1 - ind g m ≤ 1 by simp only [ind]; split_ifs <;> norm_num)]
            rw [← ez]; exact dX (dX (eA.mpr (d2.mp hm).2) (by positivity)) hπ0
        _ ≤ (M : ℝ) * dx n := by
            rw [← ed]; exact dW (by simp only [dx, πm, S, M]; linarith) (by positivity)
    set T := (1 / 2 : ℝ) * ε ^ (-(15 / 16 : ℝ)); have hT2 : 2 < ε ^ (-(15 / 16 : ℝ)) := fD
      (by rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← eW, ← fC eV.le]
          conv_lhs => rw [← rpow_one 2]
          exact rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num) : (2 : ℝ) < 16 ^ (15 / 16 : ℝ))
      (by have hr := gn hε hεlt.le (by norm_num : -(15 / 16 : ℝ) ≤ 0)
          rwa [one_div, inv_rpow (by norm_num), ← gw (_ ^ _),
            ← fC (by norm_num), show -(15 / 16 : ℝ) * -1 = 15 / 16 by norm_num] at hr)
    have hM1 : 1 ≤ M := fG (mod_cast eU hε (by linarith) (by norm_num))
    have hIcc : Icc 1 M = insert 1 S := by ext m; simp only [d2, gl, S]; omega
    have hmk : (dq n).sum (fun g => if ε ^ (-(15 / 16 : ℝ)) < |(dv n g : ℝ) - dx n|
        then dt n g else 0) ≤ (M : ℝ) * dx n / T ^ 2 := (eH (by positivity)).mpr
      (dY (by
        rw [gr]; refine ee fun g _ => ?_; split_ifs with hgt
        · have hR : (dv n g : ℝ) - dx n = (R2 g - μ2) + ((if ∃ k, g k =
            1 then (1 : ℝ) else 0) - 1) := by
            simp only [dv, M, hIcc, sum_insert (show (1 : ℕ) ∉ S by simp [S]), Nat.cast_add,
              show ((S.sum fun m => if ∃ k : dp n, g k = m then m else 0 : ℕ) : ℝ) = R2 g by
                rw [gz]; exact d5 rfl fun _ _ => by
                  simp only [ind]; split_ifs <;> simp,
              dx, μ2, πm, S]; split_ifs <;> push_cast <;> ring
          have h1b : |(if ∃ k : dp n, g k = 1 then (1 : ℝ) else 0) - 1| ≤ 1 :=
            by split_ifs <;> norm_num
          have := e7 (R2 g - μ2) ((if ∃ k, g k = 1 then (1 : ℝ) else 0) - 1); rw [← hR] at this
          exact dW (by
            rw [← sq_abs (R2 g - μ2)]
            exact d4 (by positivity) (by simp only [T]; linarith) 2)
            (dB n g)
        · rw [zero_mul]; exact d7 (dB n g) (ew _)) hvar)
    refine dY hmk ?_
    have hTsq : T ^ 2 = (1 / 4 : ℝ) * ε ^ (-(15 / 8 : ℝ)) := by
      simp only [T, f3]; rw [← eW (ε ^ _), ← fC hε.le]; norm_num
    calc _ ≤ ε ^ (-(3 / 4 : ℝ)) * ((-log ε) / ε) / ((1 / 4 : ℝ) * ε ^ (-(15 / 8 : ℝ))) := by
          rw [hTsq]; exact d0 (em (fA (by positivity))
            ((eH hε).mpr (by rwa [e9])) (by linarith) (by positivity)) (by
              positivity)
      _ = 4 * (ε ^ (1 / 8 : ℝ) * (-log ε)) := by
          have : ε ^ (-(3 / 4 : ℝ)) / ε / ε ^ (-(15 / 8 : ℝ)) = ε ^ (1 / 8 : ℝ) := by
            rw [gX, gX, ← gw ε, ← gd hε.le, ← eZ hε, ← eZ hε]; norm_num
          rw [← this]; ring
  · refine eb ?_ (by simpa only [eJ] using (c7 (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 128)
    filter_upwards [d1 1000, c4,
      c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256)), dF] with
      n _ hε hεlt ⟨hMn, _, _, hzb⟩
    set ε := saddleScale n; set q := exp (-ε); set M := cutoffMult n; set I := dp n
    rw [ey (es fun g _ => by split_ifs; exacts [dB n g, le_rfl])]
    have hpp : ∀ m ∈ Icc (M + 1) n, ∀ k1 k2 : I, k1 ≠ k2 →
        (dq n).sum (fun g => if g k1 = m ∧ g k2 = m then dt n g else 0) =
          qp n k1.1 m * qp n k2.1 m := fun m hm k1 k2 hne => by
      have hmr : m ∈ range (n + 1) := d8.mpr (by have := (d2.mp hm).2; omega)
      have hne12 : k1.1 ≠ k2.1 := fun e => hne (Subtype.ext e)
      rw [d5 rfl fun g _ => show _ = dt n g * I.attach.prod
          (fun k => if (k.1 = k1.1 ∨ k.1 = k2.1) → g k = m then (1 : ℝ) else 0) by
        by_cases h : g k1 = m ∧ g k2 = m
        · rw [if_pos h, prod_eq_one fun k _ => if_pos fun hk =>
            hk.elim (fun e => Subtype.ext e ▸ h.1) (fun e => Subtype.ext e ▸ h.2), eO]
        · rw [if_neg h, eq_comm, mul_eq_zero]; right; refine prod_eq_zero_iff.mpr ?_
          by_cases h1 : g k1 = m
          · exact ⟨k2, eG _ _, by simp [show g k2 ≠ m from fun e => h ⟨h1, e⟩]⟩
          · exact ⟨k1, eG _ _, by simp [h1]⟩]
      have hind := dC n (fun k r => if (k = k1.1 ∨ k = k2.1) → r = m then (1 : ℝ) else 0)
      dsimp only [I]; rw [hind,
        ← mul_prod_erase _ _ k1.2, ← mul_prod_erase _ _ (mem_erase.mpr ⟨hne12.symm, k2.2⟩),
        prod_eq_one fun k hk => by
          simpa [ne_of_mem_erase (mem_of_mem_erase hk),
            ne_of_mem_erase hk] using (hzb k (mem_of_mem_erase (mem_of_mem_erase hk))).2.1]
      simp [hmr]
    have hun : (dq n).sum (fun g => if dw n g ≠ 0 then dt n g else 0) ≤
        (Icc (M + 1) n).sum (fun m => (I.sum (fun k => qp n k m)) ^ 2) := by
      refine dY (ee fun g hg => show _ ≤ (Icc (M + 1) n).sum (fun m =>
          I.attach.sum (fun k1 => I.attach.sum (fun k2 =>
            if k1 ≠ k2 ∧ g k1 = m ∧ g k2 = m then dt n g else 0))) by
        split_ifs with hd
        · have hex : ∃ m ∈ Icc (M + 1) n, ∃ k1 k2 : I, k1 ≠ k2 ∧ g k1 = m ∧ g k2 = m := by
            by_contra hall; refine mt (dn n M g).2.mpr hd fun m hm k1 k2 h1 h2 => ?_
            by_contra hne; have := d8.mp (ep.mp hg k1)
            exact hall ⟨m, d2.mpr ⟨by omega, by omega⟩, k1, k2, hne, h1, h2⟩
          rcases hex with ⟨m0, hm0, k1, k2, hne, h1, h2⟩
          refine dY ?_ (gS (fun _ _ => es fun _ _ => es fun _ _ =>
            by split_ifs; exacts [dB n g, le_rfl]) hm0)
          refine dY ?_ (gS (fun _ _ => es fun _ _ =>
            by split_ifs; exacts [dB n g, le_rfl]) (eG _ k1))
          exact dY (by rw [if_pos ⟨hne, h1, h2⟩]) (gS
            (fun _ _ => by split_ifs; exacts [dB n g, le_rfl]) (eG _ k2))
        · exact es fun _ _ => es fun _ _ => es fun _ _ =>
            by split_ifs; exacts [dB n g, le_rfl]) ?_
      rw [sum_comm]; refine ee fun m hm => ?_
      rw [sum_comm, ← sum_attach I, sq, sum_mul_sum]; refine ee fun k1 _ => ?_
      rw [sum_comm]; refine ee fun k2 _ => ?_
      by_cases hne : k1 ≠ k2
      · simpa [hne] using (hpp m hm k1 k2 hne).le
      · simp [hne, mul_nonneg (dA _ _ _) (dA _ _ _)]
    have hsm : ∀ m ∈ Icc (M + 1) n, I.sum (fun k => qp n k m) ≤ 4 / (ε * (m : ℝ) ^ 2) :=
      fun m hm => by
      have hm1 := (d2.mp hm).1; set u := q ^ m
      have hu1 : u < 1 := ex (d3 _).le (d9.mpr (by linarith)) (show _ ≠ 0 by omega)
      have h1 : I.sum (fun k => qp n k m) ≤ 4 * ε * (range (n + 1)).sum (fun j => (j : ℝ) *
        u ^ j) := by
        rw [ed]
        refine dY (ee fun k hk => show _ ≤ 4 * ε * (((k - 1 : ℕ) : ℝ) * u ^ (k -
          1)) by
          have h1q : 1 - q ^ (k - 1) ≤ ((k - 1 : ℕ) : ℝ) * ε := by
            rw [show q ^ (k - 1) = exp (-(((k - 1 : ℕ) : ℝ) * ε)) by
              simp only [q, ← ea]; congr 1; ring]
            linarith [eg (-(((k - 1 : ℕ) : ℝ) * ε))]
          have hqu : exp (-saddleScale n) ^ ((k - 1) * m) = u ^ (k - 1) := by
            simp only [u, q, ε, ← gs, e9]
          unfold qp dl; rw [if_neg (by omega : ¬ m ≤ M), hqu]
          have hinv4 : (tZ n k)⁻¹ ≤ 4 * (((k - 1 : ℕ) : ℝ) * ε) :=
            dY (hzb k hk).2.2.2.2.2.1 (by linarith)
          exact (dX hinv4 (eL (fU (d3 (-ε)) m).le (k - 1))).trans (gh (by ring))) ?_
        rw [show I.sum (fun k => 4 * ε * (((k - 1 : ℕ) : ℝ) * u ^ (k - 1))) =
          (Icc 1 n).sum (fun j => 4 * ε * ((j : ℝ) * u ^ j)) from sum_bij (fun k _ => k - 1)
            (fun k hk => by have := d2.mp hk; exact d2.mpr ⟨by omega, by omega⟩)
            (fun a ha b hb h => by have := d2.mp ha; have := d2.mp hb; omega)
            (fun j hj => ⟨j + 1, by have := d2.mp hj; exact d2.mpr ⟨by omega, by omega⟩, by omega⟩)
            fun _ _ => rfl]
        exact eT
          (fun j hj => d8.mpr (by have := (d2.mp hj).2; omega)) fun _ _ _ =>
            by positivity
      have h2 : (range (n + 1)).sum (fun j => (j : ℝ) * u ^ j) ≤ u / (1 - u) ^ 2 := by
        rw [eH (by positivity), e9, (dd u n).1]
        have : 0 < 1 - u := by linarith
        linarith [show 0 ≤ u ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * (1 - u) + u) by positivity]
      have h3 : u / (1 - u) ^ 2 ≤ 1 / ((m : ℝ) * ε) ^ 2 := by
        have hmp : 0 < (m : ℝ) := ec.mpr (by omega)
        have := (di hε m (by omega)).2
        have hd := d0 this (ew (m : ℝ))
        rwa [show (m : ℝ) ^ 2 * u / (1 - u) ^ 2 / (m : ℝ) ^ 2 = u / (1 - u) ^ 2 by field_simp,
          show 1 / ε ^ 2 / (m : ℝ) ^ 2 = 1 / ((m : ℝ) * ε) ^ 2 by field_simp] at hd
      calc _ ≤ 4 * ε * (1 / ((m : ℝ) * ε) ^ 2) :=
            dY h1 (dW (dY h2 h3) (by positivity))
        _ = 4 / (ε * (m : ℝ) ^ 2) := by field_simp
    have hMg : (64 : ℝ) ≤ ε ^ (-(3 / 4 : ℝ)) := dY (by
      rw [show (1 / 256 : ℝ) = (2 : ℝ) ^ (-(8 : ℝ)) by norm_num, ← fC eV.le]; norm_num :
        (64 : ℝ) ≤ (1 / 256) ^ (-(3 / 4 : ℝ))) (gn hε hεlt.le (by norm_num))
    have hM2 : 2 ≤ M := fG (by linarith)
    have hMlb : (1 / 2 : ℝ) * ε ^ (-(3 / 4 : ℝ)) ≤ (M : ℝ) := by
      have hfl : ε ^ (-(3 / 4 : ℝ)) < (M : ℝ) + 1 := eN _; linarith
    have htel : ∀ L : ℕ, (range L).sum (fun j => (1 : ℝ) / ((M + 1 + j : ℕ) : ℝ) ^ 4) ≤
        1 / (M : ℝ) ^ 3 - 1 / ((M + L : ℕ) : ℝ) ^ 3 := fun L => by
      induction L with
      | zero => simp
      | succ t ih =>
        rw [fY]; set a : ℝ := ((M + t : ℕ) : ℝ); have ha : 0 < a := ec.mpr (by omega)
        suffices 1 / (a + 1) ^ 4 ≤ 1 / a ^ 3 - 1 / (a + 1) ^ 3 by
          simpa [a, show ((M + 1 + t : ℕ) : ℝ) = ((M + t : ℕ) : ℝ) + 1 by push_cast; ring,
            show ((M + (t + 1) : ℕ) : ℝ) = ((M + t : ℕ) : ℝ) + 1 by
              push_cast; ring] using eM ih this
        rw [div_sub_div _ _ (by positivity) (by positivity), eI (by positivity) (by positivity)]
        linarith [show 0 ≤ (a + 1) ^ 3 * (2 * a ^ 3 + 6 * a ^ 2 + 4 * a + 1) by positivity]
    refine dY hun ?_
    calc _ ≤ (Icc (M + 1) n).sum (fun m => (16 / ε ^ 2) * (1 / (m : ℝ) ^ 4)) :=
          ee fun m hm => by
            have hp2 := d4 (es fun k _ => dA n k m) (hsm m hm) 2
            rwa [show (4 / (ε * (m : ℝ) ^ 2)) ^ 2 = 16 / ε ^ 2 * (1 / (m : ℝ) ^ 4) by ring] at hp2
      _ ≤ (16 / ε ^ 2) * (1 / (M : ℝ) ^ 3) := by
          rw [← ed]; refine dW ?_ (by positivity)
          rw [show (Icc (M + 1) n).sum (fun m => (1 : ℝ) / (m : ℝ) ^ 4) =
              (range (n - M)).sum (fun j => (1 : ℝ) / ((M + 1 + j : ℕ) : ℝ) ^ 4) from
            sum_bij (fun m _ => m - (M + 1)) (fun m hm => d8.mpr (by have := d2.mp hm; omega))
              (fun a ha b hb h => by have := (d2.mp ha).1; have := (d2.mp hb).1; omega)
              (fun j hj => ⟨M + 1 + j, d2.mpr ⟨by omega,
                by have hj' : j < n - M := d8.mp hj; omega⟩, by omega⟩)
              fun m hm => congr_arg (fun t : ℕ => (1 : ℝ) / (t : ℝ) ^ 4)
                (Nat.add_sub_of_le (d2.mp hm).1).symm]
          exact dY (htel (n - M))
            (by linarith [show (0 : ℝ) ≤ 1 / ((M + (n - M) : ℕ) : ℝ) ^ 3 by positivity])
      _ ≤ (16 / ε ^ 2) * (1 / ((1 / 2 : ℝ) * ε ^ (-(3 / 4 : ℝ))) ^ 3) :=
          dW (eD (by positivity)
            (d4 (by positivity) hMlb 3)) (by positivity)
      _ = 128 * ε ^ (1 / 4 : ℝ) := by
          rw [f3, ← eW (ε ^ _), ← fC hε.le,
            show -(3 / 4 : ℝ) * ((3 : ℕ) : ℝ) = -(9 / 4 : ℝ) by norm_num]
          have hc : (1 / ε ^ 2) * (1 / ε ^ (-(9 / 4 : ℝ))) = ε ^ (1 / 4 : ℝ) := by
            rw [one_div, one_div, ← gd hε.le, show (ε ^ 2)⁻¹ = ε ^ (-(2 : ℝ)) by
              rw [gd hε.le]; norm_cast, ← eZ hε]; norm_num
          rw [← hc]; ring
private lemma dO (n : ℕ) (hn : 10000 ≤ n) (hε : 0 < saddleScale n)
    (hεlt : saddleScale n < 1 / 65536) (hMn : cutoffMult n < n)
    (hzb : ∀ k ∈ dp n, 1 ≤ tZ n k ∧ (range (n + 1)).sum (qp n k) = 1 ∧
      partPartitionFn n k - tZ n k =
        exp (-saddleScale n) ^ ((k - 1) * (n + 1)) / (1 - exp (-saddleScale n) ^ (k - 1)) ∧
      tZ n k ≤ partPartitionFn n k ∧
      partPartitionFn n k - tZ n k ≤ 2 / saddleScale n * exp (-(n : ℝ) * saddleScale n) ∧
      (tZ n k)⁻¹ ≤ 4 * (1 - exp (-saddleScale n) ^ (k - 1)) ∧
      (tZ n k)⁻¹ ≤ 4 * (1 - exp (-saddleScale n) ^ k)) :
    let K := Nat.floor (1 / saddleScale n) + 1
    let S := Icc (2 * K) (20 * K)
    ((dq n).filter fun g => K < (S.filter fun k => ¬ ∀ h : k ∈ dp n, g ⟨k, h⟩ ≤ 1).card).sum
      (dt n) ≤ exp (-(1 / (64 * saddleScale n))) := by
  set I := dp n; set M := cutoffMult n; set ε := saddleScale n; set q := exp (-ε); set Ω := dq n
  set K := Nat.floor (1 / ε) + 1; set S := Icc (2 * K) (20 * K)
  have hKgt : 1 / ε < (K : ℝ) := by simp only [K]; push_cast; exact eN _
  rcases dh (by omega) hε (by linarith) with ⟨hK4, h20K, hkw⟩
  have hSI : S ⊆ I := fun k hk => by
    rcases d2.mp hk with ⟨a, b⟩; dsimp only [K, ε] at a b; exact d2.mpr ⟨by omega, by omega⟩
  have hM64 : 64 ≤ M := fG (dY
    (show (64 : ℝ) ≤ (65536 : ℝ) ^ (3 / 4 : ℝ) by
      rw [show (65536 : ℝ) = (16 : ℝ) ^ (4 : ℕ) by norm_num, ← eW, ← fC (by norm_num)]; norm_num)
    (by
      rw [show (65536 : ℝ) ^ (3 / 4 : ℝ) = ((1 / 65536 : ℝ)) ^ (-(3 / 4 : ℝ)) by
        rw [one_div, inv_rpow (by norm_num), gd (by norm_num), inv_inv]]
      exact gn hε hεlt.le (by norm_num)))
  let mask : (I → ℕ) → (I → ℕ) := fun g k => if k.1 ∈ S ∧ g k ≤ 1 then 0 else g k
  let Bset : (I → ℕ) → Finset ℕ := fun b => S.filter (fun k => ∀ h : k ∈ I, b ⟨k, h⟩ = 0)
  have hsd : ∀ g : I → ℕ, S \ Bset (mask g) = S.filter fun k => ¬ ∀ h : k ∈ I, g ⟨k, h⟩ ≤ 1 := by
    intro g; refine Finset.ext_iff.mpr fun k => ?_
    simp only [Finset.mem_sdiff, Bset, dZ, mask]; constructor
    · rintro ⟨hkS, h⟩; refine ⟨hkS, fun hall => h ⟨hkS, fun hki => if_pos ⟨hkS, hall hki⟩⟩⟩
    · rintro ⟨hkS, h⟩; refine ⟨hkS, fun ⟨_, hall⟩ => h fun hki => ?_⟩
      have hk0 := hall hki; by_cases hle : g ⟨k, hki⟩ ≤ 1; · exact hle
      · rw [if_neg (fun c => hle c.2)] at hk0; exact absurd (hk0 ▸ fe 1) hle
  refine dY (gh (congr_arg (fun F : Finset (I → ℕ) => F.sum (dt n))
    (show (Ω.filter fun g => K < (S.filter fun k => ¬ ∀ h : k ∈ I, g ⟨k, h⟩ ≤ 1).card) =
        Ω.filter fun g => K < (S \ Bset (mask g)).card from Finset.ext_iff.mpr fun g => by
      simp only [dZ]; exact and_congr_right fun _ => by rw [hsd g]))) ?_
  have hq0 : 0 < q := d3 _; have hq1 : q < 1 := d9.mpr (by linarith)
  have hmk : (Ω.filter fun g => K < (S \ Bset (mask g)).card).sum (dt n) * (4 : ℝ) ^ K ≤
      S.prod (fun k => 1 + 3 * (1 - qp n k 0 - qp n k 1)) := by
    refine dY (show _ ≤ Ω.sum fun g => dt n g *
        I.attach.prod fun k => if k.1 ∈ S ∧ 2 ≤ g k then (4 : ℝ) else 1 by
      rw [sum_filter, gr]; refine ee fun g _ => ?_; split_ifs with hgt
      · refine dW ?_ (dB n g)
        rw [← prod_filter, prod_const]
        refine pow_le_pow_right₀ (by norm_num) (dY (by omega : K ≤ (S \ Bset (mask g)).card) ?_)
        refine card_le_card_of_injOn (fun x => if hx : x ∈ S then (⟨x, hSI hx⟩ : I)
            else ⟨2, d2.mpr ⟨le_rfl, by omega⟩⟩)
          (fun x hx => by
            rcases Finset.mem_sdiff.mp (mem_coe.mp hx) with ⟨hxS, hxB⟩; dsimp only; rw [dif_pos hxS]
            refine mem_coe.mpr (dZ.mpr ⟨eG _ _, hxS, ?_⟩)
            simp only [Bset, dZ, hxS, true_and, mask] at hxB
            by_contra hlt
            exact hxB fun hi => if_pos (show g ⟨x, hi⟩ ≤ 1 by omega))
          fun a ha b hb h => by
            have haS := (Finset.mem_sdiff.mp (mem_coe.mp ha)).1
            have hbS := (Finset.mem_sdiff.mp (mem_coe.mp hb)).1
            dsimp only at h; rw [dif_pos haS, dif_pos hbS] at h; exact congr_arg Subtype.val h
      · rw [zero_mul]
        exact d7 (dB n g) (gf fun _ _ => by split_ifs <;> norm_num)) ?_
    rw [dC n (fun k r => if k ∈ S ∧ 2 ≤ r then (4 : ℝ) else 1),
      ← prod_subset hSI (fun k hk hkS => by simpa [hkS] using (hzb k hk).2.1)]
    refine gh (fF rfl fun k hk => ?_)
    have hs := (hzb k (hSI hk)).2.1
    rw [show range (n + 1) = ({0, 1} : Finset ℕ) ∪ Icc 2 n by
      ext r; simp only [d8, mem_union, gl, fw, d2]; omega,
      sum_union (by simp [disjoint_left]), sum_pair (by omega)] at hs ⊢
    simp only [hk, true_and, show ¬ 2 ≤ 0 by omega, show ¬ 2 ≤ 1 by omega, if_false, eO]
    rw [show (Icc 2 n).sum (fun r => qp n k r * if 2 ≤ r then (4 : ℝ) else 1) =
      4 * (Icc 2 n).sum (qp n k) by
      rw [ed]
      exact d5 rfl fun r hr => by rw [if_pos (d2.mp hr).1, e9]]; linarith
  have hp2s : S.sum (fun k => 1 - qp n k 0 - qp n k 1) ≤ (1 / 6 : ℝ) * (K : ℝ) := by
    have hp2 : ∀ k ∈ S, 1 - qp n k 0 - qp n k 1 ≤ 2 * q ^ (2 * k) + 2 * exp (-64) :=
      fun k hk => by
      have hk1 : 1 ≤ k := by have := (d2.mp hk).1; omega
      have hkε := (hkw k hk).1; rcases hzb k (hSI hk) with ⟨h1le, hs, _, _, _, _, _⟩
      rw [show range (n + 1) = (({0, 1} : Finset ℕ) ∪ Icc 2 M) ∪ Icc (M + 1) n by
        ext r; simp only [d8, mem_union, gl, fw, d2]; omega,
        sum_union (disjoint_left.mpr fun _ a b => by
          simp only [mem_union, gl, fw, d2] at a b; omega),
        sum_union (by simp [disjoint_left]), sum_pair (by omega)] at hs
      have hk1r : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * ε := by
        have : ((k - 1 : ℕ) : ℝ) * ε = (k : ℝ) * ε - ε := by rw [f8 hk1]; ring
        linarith
      have h1q : 1 / 2 ≤ 1 - q ^ (k - 1) := by
        linarith [show q ^ (k - 1) ≤ exp (-1) by
          simp only [q, ← ea]; exact ei.mpr (by linarith), c9]
      have h1qk : 1 / 2 ≤ 1 - q ^ k := dY h1q
        (by linarith [eh hq0.le hq1.le (by omega : k - 1 ≤ k)])
      have ha : (Icc 2 M).sum (qp n k) ≤ 2 * q ^ (2 * k) := dY (ee fun r hr => by
        unfold qp dl; rw [if_pos (d2.mp hr).2]
        exact e4 (eL (d3 _).le _) (gk h1le))
        (dY (dE hq0.le hq1 hk1 2 M) (by
          rw [e9 k 2]
          calc q ^ (2 * k) / (1 - q ^ k) ≤ q ^ (2 * k) / (1 / 2) :=
                fQ (eL hq0.le _) (by norm_num) h1qk
            _ = 2 * q ^ (2 * k) := by ring))
      have hk2 : 2 ≤ k := by have := (d2.mp hk).1; dsimp only [K, ε] at this; omega
      have hb : (Icc (M + 1) n).sum (qp n k) ≤ 2 * exp (-64) :=
        dY (ee fun r hr => by
          unfold qp dl; rw [if_neg (by have := (d2.mp hr).1; omega : ¬ r ≤ M)]
          exact e4 (eL (d3 _).le _) (gk h1le))
          (dY (dE hq0.le hq1 (by omega : 1 ≤ k - 1) (M + 1) n) (by
            have hqM : q ^ ((k - 1) * (M + 1)) ≤ exp (-64) := by
              simp only [q, ← ea]; refine ei.mpr ?_
              have hm64 := em hk1r
                (show (64 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 64 ≤ M + 1))
                (by norm_num) (by positivity)
              rw [gP]; linarith
            calc q ^ ((k - 1) * (M + 1)) / (1 - q ^ (k - 1))
                ≤ q ^ ((k - 1) * (M + 1)) / (1 / 2) := fQ (eL hq0.le _) (by norm_num) h1q
              _ ≤ 2 * exp (-64) := by linarith))
      linarith
    have hgS : S.sum (fun k => q ^ (2 * k)) ≤ (1 / 50 : ℝ) * (K : ℝ) := dY
      (dE hq0.le hq1 (by omega) (2 * K) (20 * K)) (by
        have hq2 : ε ≤ 1 - q ^ 2 := by
          simpa [q, ← exp_nat_mul, show (2 : ℝ) * -ε = -(2 * ε) by ring] using
            da (by positivity : 0 ≤ 2 * ε) (by linarith)
        have hq4 : q ^ (2 * (2 * K)) ≤ 1 / 50 := dY
          (show q ^ (2 * (2 * K)) ≤ exp (-4) by
            simp only [q, ← ea]; refine ei.mpr ?_
            push_cast; linarith [(fd hε).mp hKgt.le]) (by
          rw [gx, fg]; refine eD (by norm_num) ?_
          have : (2.7 : ℝ) ^ 4 ≤ exp 4 := by
            rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, ea]
            exact d4 (by norm_num)
              ((by norm_num : (2.7 : ℝ) ≤ 2.7182818283).trans exp_one_gt_d9.le) 4
          linarith)
        rw [div_eq_mul_one_div]; exact em hq4 (dY (eD hε hq2) hKgt.le)
          (one_div_nonneg.mpr (by linarith)) (by norm_num))
    have he64 : exp (-64) ≤ 1 / 1000 := by
      rw [gx, fg]; refine eD (by norm_num) ?_
      linarith [dY (d4 eV.le (by linarith [eg (1 : ℝ)]) 10)
        (by rw [← ea]; exact ei.mpr (by norm_num) : exp 1 ^ 10 ≤ exp 64)]
    calc _ ≤ 2 * S.sum (fun k => q ^ (2 * k)) + (S.card : ℝ) * (2 * exp (-64)) := by
          simpa [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] using ee hp2
      _ ≤ 2 * ((1 / 50 : ℝ) * (K : ℝ)) + (19 * (K : ℝ)) * (2 * (1 / 1000)) :=
          eM (by linarith)
          (em (by rw [fP]; exact_mod_cast (show 20 * K + 1 - 2 * K ≤ 19 * K by omega))
            (by linarith) (by positivity) (by positivity))
      _ ≤ (1 / 6 : ℝ) * (K : ℝ) := by
          have hK0 : (0 : ℝ) ≤ (K : ℝ) := ef K; linarith
  have hpr : S.prod (fun k => 1 + 3 * (1 - qp n k 0 - qp n k 1)) ≤ exp ((1 / 2 : ℝ) * (K : ℝ)) :=
    dY (by
      rw [exp_sum]; exact pLP (fun k hk => by
        have : qp n k 0 + qp n k 1 ≤ 1 := by
          rw [← (hzb k (hSI hk)).2.1, ← sum_pair (by omega : 0 ≠ 1)]
          exact eT (fun r hr => by
            simp only [gl, fw] at hr
            rcases hr with rfl | rfl <;> exact d8.mpr (by omega))
            fun _ _ _ => dA _ _ _
        linarith) fun k _ => by
          rw [add_comm (1 : ℝ)]; exact eg (3 * (1 - qp n k 0 - qp n k 1)))
      (ei.mpr (by rw [← ed]; exact (dW hp2s (by norm_num : (0 : ℝ) ≤ 3)).trans (by linarith)))
  have h4K : exp (K : ℝ) ≤ (4 : ℝ) ^ K := by
    rw [show (K : ℝ) = (K : ℕ) * (1 : ℝ) by ring, ea]
    exact d4 (d3 1).le (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 4)) K
  refine dY ((eH (by positivity)).mpr hmk) (dY (fE (d3 _).le hpr (d3 _) h4K) ?_)
  rw [← exp_sub]; refine ei.mpr ?_
  have : 1 / (64 * ε) = (1 / 64 : ℝ) * (1 / ε) := by ring
  linarith [show 0 < 1 / ε by positivity]
private noncomputable def dP (n : ℕ) (g : dp n → ℕ) (k : dp n) : ℕ :=
  let K := Nat.floor (1 / saddleScale n) + 1
  if k.1 ∈ Icc (2 * K) (20 * K) ∧ g k ≤ 1 then 0 else g k
private noncomputable def dQ (n : ℕ) (h : dp n → ℕ) : Finset ℕ :=
  let K := Nat.floor (1 / saddleScale n) + 1
  (Icc (2 * K) (20 * K)).filter fun k => ∀ hk : k ∈ dp n, h ⟨k, hk⟩ = 0
private def dR (n : ℕ) (h : dp n → ℕ) : Prop :=
  let K := Nat.floor (1 / saddleScale n) + 1
  (∃ k : dp n, k.1 ∉ Icc (2 * K) (20 * K) ∧ h k = 1) ∧ (Icc (2 * K) (20 * K) \ dQ n h).card ≤ K
private noncomputable def dS (n : ℕ) (g : dp n → ℕ) : ℝ :=
  (if du n g + dw n g = n + dv n g
    then dt n g * exp (saddleScale n * ((dv n g : ℝ) - dx n - (dw n g : ℝ)))
    else 0) -
  (if du n g = n + Nat.floor (dx n) then dt n g else 0)
private lemma dT : ∀ᶠ n in atTop,
    ∀ (d : DecidablePred fun g : dp n → ℕ => ¬ dR n (dP n g)),
    saddleScale n ^ (-(3 / 2 : ℝ)) *
        |(@Finset.filter _ _ d (dq n)).sum (dS n)| ≤
      4 * saddleScale n ^ (-(3 / 2 : ℝ)) * exp (-(1 / (128 * saddleScale n))) := by
  filter_upwards [d1 10000, c4, c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 65536)),
    dF, dG.2.2] with n hn hε hεlt ⟨hMn, _, _, hzb⟩ ⟨hmu1, _⟩ d
  classical
  set ε := saddleScale n; set K := Nat.floor (1 / ε) + 1; set S := Icc (2 * K) (20 * K)
  have hterm_eq : ∀ g, dS n g = (if du n g + dw n g = n + dv n g
      then dt n g * exp (ε * ((dv n g : ℝ) - dx n - (dw n g : ℝ))) else 0) -
      (if du n g = n + Nat.floor (dx n) then dt n g else 0) := fun _ => rfl
  have hmask_eq : ∀ g k, dP n g k = if k.1 ∈ S ∧ g k ≤ 1 then 0 else g k := fun _ _ => rfl
  set I := dp n; set M := cutoffMult n; set q := exp (-ε); set Ω := dq n
  rcases dh (by omega) hε (by linarith) with ⟨hK4, h20K, _⟩
  have hK1 : 1 ≤ K := fO _; have hKgt : 1 / ε < (K : ℝ) := by simp only [K]; push_cast; exact eN _
  have hKub : (K : ℝ) * ε ≤ 1 + ε := by
    simp only [K]; push_cast; rw [add_mul, eY]
    linarith [(eH hε).mp (fA (show 0 ≤ 1 / ε by positivity))]
  have htub : ∀ g, |dS n g| ≤ 2 * exp (ε ^ (-(1 / 2 : ℝ))) * dt n g := fun g => by
    have hR : (dv n g : ℝ) ≤ (M : ℝ) ^ 2 := by
      simpa [sq] using (eA.mpr (dY (ee fun m hm => show _ ≤ M by
        split_ifs; exacts [(d2.mp hm).2, fe _])
        (by rw [fH, fP, show M + 1 - 1 = M by omega, fb])) :
        (dv n g : ℝ) ≤ ((M * M : ℕ) : ℝ))
    have he : exp (ε * ((dv n g : ℝ) - dx n - (dw n g : ℝ))) ≤ exp (ε ^ (-(1 / 2 : ℝ))) :=
      ei.mpr (dY (dW
        (show (dv n g : ℝ) - dx n - (dw n g : ℝ) ≤ (M : ℝ) ^ 2 by
          have hdn : (0 : ℝ) ≤ (dw n g : ℝ) := ef _
          linarith [hR, hmu1, hdn]) hε.le) (by
        calc ε * (M : ℝ) ^ 2 ≤ ε ^ (1 : ℝ) * (ε ^ (-(3 / 4 : ℝ))) ^ (2 : ℕ) := by
              rw [rpow_one]; exact dW (d4 (by positivity) (fA (by positivity)) 2) hε.le
          _ = ε ^ (-(1 / 2 : ℝ)) := by
              rw [← eW (ε ^ _), ← fC hε.le, ← eZ hε]; norm_num))
    rw [hterm_eq]; refine dY (abs_sub _ _) ?_; have hw := dB n g
    have h1e := one_le_exp (show 0 ≤ ε ^ (-(1 / 2 : ℝ)) by positivity)
    split_ifs <;> simp only [abs_zero, d6 hw, d6 (d7 hw (d3 _).le)]
    · linarith [dW he hw, dW h1e hw]
    · linarith [dW he hw, d7 (d3 (ε ^ (-(1 / 2 : ℝ)))).le hw]
    · linarith [dW h1e hw, d7 (d3 (ε ^ (-(1 / 2 : ℝ)))).le hw]
    · simp only [e6]; positivity
  have hp1 : (Ω.filter fun g => ¬ ∃ k : I, k.1 ∉ S ∧ dP n g k = 1).sum (dt n) ≤
      exp (-(1 / (64 * ε))) := by
    set J := Icc K (2 * K - 1); have hJI : J ⊆ I := fun k hk => by
      rcases d2.mp hk with ⟨a, b⟩; dsimp only [K, ε] at a b; exact d2.mpr ⟨by omega, by omega⟩
    refine dY (show (Ω.filter fun g => ¬ ∃ k : I, k.1 ∉ S ∧ dP n g k = 1).sum (dt n) ≤
        Ω.sum fun g => dt n g *
          I.attach.prod fun k => if k.1 ∈ J ∧ g k = 1 then (0 : ℝ) else 1 by
      rw [sum_filter]; refine ee fun g _ => ?_
      by_cases hno : ¬ ∃ k : I, k.1 ∉ S ∧ dP n g k = 1
      · rw [if_pos hno, prod_eq_one (fun k _ => if_neg (by
          rintro ⟨hkJ, hgk⟩; have hkS : k.1 ∉ S := fun hs => by
            have := (d2.mp hkJ).2; have := (d2.mp hs).1; omega
          exact hno ⟨k, hkS, by rw [hmask_eq, if_neg (fun c => hkS c.1)]; exact hgk⟩)), eO]
      · rw [if_neg hno]; refine d7 (dB n g) (gf fun k _ => ?_)
        by_cases hc : k.1 ∈ J ∧ g k = 1 <;> simp [hc]) ?_
    rw [dC n (fun k r => if k ∈ J ∧ r = 1 then (0 : ℝ) else 1),
      ← prod_subset hJI (fun k hk hkJ => by simpa [hkJ] using (hzb k hk).2.1),
      fF rfl fun k hk => show _ = 1 - qp n k 1 by
        have hs := (hzb k (hJI hk)).2.1; rw [← fS _ _ (d8.mpr (by omega : 1 < n + 1))] at hs ⊢
        simp only [hk, true_and, if_true, eJ, gH]
        rw [d5 rfl fun r hr => show qp n k r * (if r = 1 then 0 else 1) = qp n k r by
          rw [if_neg (ne_of_mem_erase hr), eO]]; linarith]
    refine dY (pLP (fun k hk => by
      linarith [(hzb k (hJI hk)).2.1, gS (fun r _ => dA n k r)
        (d8.mpr (by omega : 1 < n + 1))]) fun k hk => show _ ≤ exp (-(1 / 64 : ℝ)) by
      rcases d2.mp hk with ⟨hk1, hk2⟩; have hkε1 : 1 ≤ (k : ℝ) * ε := (fd hε).mp
        (by linarith [show (K : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1])
      have hkε2 : (k : ℝ) * ε ≤ 2 + 2 * ε := by
        linarith [dX (show (k : ℝ) ≤ 2 * (K : ℝ) by exact_mod_cast (by omega : k ≤ 2 * K)) hε.le]
      have hql : (1 / 8 : ℝ) ≤ q ^ k := dY (by
        have he2 : exp (2 : ℝ) ≤ 7.4 := by
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, ea]
          exact (d4 (d3 1).le
            (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 2.72)) 2).trans
            (by norm_num)
        have he01 : exp (1 / 100 : ℝ) ≤ 1.02 := by
          linarith [db (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num)]
        have he201 : exp (201 / 100 : ℝ) ≤ 8 := by
          rw [show (201 / 100 : ℝ) = 2 + 1 / 100 by norm_num, eP]
          exact (em he2 he01 (d3 _).le (by norm_num)).trans (by norm_num)
        calc (1 / 8 : ℝ) = 8⁻¹ := by norm_num
          _ ≤ (exp (201 / 100 : ℝ))⁻¹ := inv_anti₀ (d3 _) he201
          _ = exp (-(201 / 100 : ℝ)) := (gx _).symm)
        (by simp only [q, ← ea]; exact ei.mpr (by linarith))
      have hZu : tZ n k ≤ 8 := dY (hzb k (hJI hk)).2.2.2.1 (by
        have hk1p : 1 ≤ k := by have := (d2.mp (hJI hk)).1; omega
        simp only [partPartitionFn]
        have hqk : q ^ k ≤ 1 / 2 := dY (by
          simp only [q, ← ea]; exact ei.mpr (by linarith)) c9
        have hqk1 : 1 / 4 ≤ 1 - q ^ (k - 1) := by
          have : q ^ (k - 1) ≤ exp (-(1 / 2 : ℝ)) := by
            simp only [q, ← ea]; refine ei.mpr ?_
            rw [f8 hk1p]; linarith
          linarith [da (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
        linarith [(fd (by linarith : 0 < 1 - q ^ k)).mpr
            (by linarith [fU (d3 (-ε)) (k * (M + 1))] : 1 - q ^ (k * (M + 1)) ≤ 2 * (1 - q ^ k)),
          (fd (by linarith : 0 < 1 - q ^ (k - 1))).mpr
            (show q ^ ((k - 1) * (M + 1)) ≤ 4 * (1 - q ^ (k - 1)) by
              have hqle : q ^ ((k - 1) * (M + 1)) ≤ 1 := eB (d3 (-ε)).le (d9.mpr (by linarith)).le
              linarith)])
      have hlb : (1 / 64 : ℝ) ≤ qp n k 1 := by
        have hM1 : 1 ≤ M := fG (mod_cast eU hε (by linarith) (by norm_num))
        unfold qp dl; rw [if_pos hM1, eO]
        have hZi0 : 0 ≤ (tZ n k)⁻¹ := inv_nonneg.mpr (by linarith [(hzb k (hJI hk)).1])
        calc (1 / 64 : ℝ) = 8⁻¹ * (1 / 8) := by norm_num
          _ ≤ (tZ n k)⁻¹ * exp (-saddleScale n) ^ k :=
              em (inv_anti₀ (by linarith [(hzb k (hJI hk)).1]) hZu) hql (by norm_num) hZi0
      linarith [eg (-(1 / 64 : ℝ))]) ?_
    rw [← exp_sum, fH, fP,
      show 2 * K - 1 + 1 - K = K by have := hK1; omega, fi]
    refine ei.mpr ?_
    rw [show -(1 / (64 * ε)) = (1 / ε) * -(1 / 64 : ℝ) by ring]; linarith
  have hpd : (Ω.filter fun g => K < (S \ dQ n (dP n g)).card).sum (dt n) ≤
      exp (-(1 / (64 * ε))) := by
    refine dY (gh (congr_arg (fun F : Finset (I → ℕ) => F.sum (dt n))
      (Finset.ext_iff.mpr fun g => by
        simp only [dZ]; refine and_congr_right fun _ => ?_
        rw [show S \ dQ n (dP n g) = S.filter fun k => ¬ ∀ h : k ∈ I, g ⟨k, h⟩ ≤ 1 from
          Finset.ext_iff.mpr fun k => by
            rw [Finset.mem_sdiff, dQ, dZ, dZ]
            change (k ∈ S ∧ ¬(k ∈ S ∧ ∀ hi : k ∈ I, dP n g ⟨k, hi⟩ = 0)) ↔ _; simp_rw [hmask_eq]
            exact ⟨fun ⟨hkS, h⟩ => ⟨hkS, fun ha => h ⟨hkS, fun hi => if_pos ⟨hkS, ha hi⟩⟩⟩,
              fun ⟨hkS, h⟩ => ⟨hkS, fun ⟨_, ha⟩ => h fun hi => by
                have e := ha hi; by_cases hl : g ⟨k, hi⟩ ≤ 1; · exact hl
                · rw [if_neg (fun c => hl c.2)] at e
                  exact absurd (e ▸ fe 1) hl⟩⟩])))
      (dO n (by omega) hε hεlt hMn hzb)
  have hpbad : (@Finset.filter _ _ d Ω).sum (dt n) ≤ 2 * exp (-(1 / (64 * ε))) := by
    refine dY (show (@Finset.filter _ _ d Ω).sum (dt n) ≤
        (Ω.filter fun g => ¬ ∃ k : I, k.1 ∉ S ∧ dP n g k = 1).sum (dt n) +
        (Ω.filter fun g => K < (S \ dQ n (dP n g)).card).sum (dt n) by
      rw [sum_filter, sum_filter, sum_filter, ← el]; refine ee fun g _ => ?_
      have hw := dB n g; by_cases h2 : ∃ k : I, k.1 ∉ S ∧ dP n g k = 1
      · by_cases h3 : K < (S \ dQ n (dP n g)).card
        · rw [if_pos h3]; split_ifs <;> linarith
        · have hg : dR n (dP n g) := ⟨h2, le_of_not_gt h3⟩
          rw [@if_neg _ (d g) (not_not.mpr hg), if_neg (not_not.mpr h2), if_neg h3]; linarith
      · rw [if_pos h2]; split_ifs <;> linarith) (by linarith)
  have hgap : exp (ε ^ (-(1 / 2 : ℝ))) * exp (-(1 / (64 * ε))) ≤ exp (-(1 / (128 * ε))) := by
    rw [← eP]; refine ei.mpr ?_
    have h12 : ε ^ (1 / 2 : ℝ) ≤ 1 / 128 := by
      rw [← fN, show (1 / 128 : ℝ) = sqrt ((1 / 128 : ℝ) ^ 2) by
        rw [gY (by norm_num)]]
      exact fZ (by linarith)
    have hm := dX h12 (gU hε.le (-1))
    rw [← eZ hε, show (1 / 2 : ℝ) + -1 = -(1 / 2) by norm_num, gw] at hm
    linarith [show (1 / 128 : ℝ) * ε⁻¹ = 1 / (128 * ε) by ring,
      show 1 / (64 * ε) = 2 * (1 / (128 * ε)) by ring]
  calc _ ≤ ε ^ (-(3 / 2 : ℝ)) * (2 * exp (ε ^ (-(1 / 2 : ℝ))) *
          (@Finset.filter _ _ d Ω).sum (dt n)) := dW
          (by rw [ed]; exact dY (fK _ _) (ee fun g _ => htub g))
          (by positivity)
    _ ≤ 4 * ε ^ (-(3 / 2 : ℝ)) * (exp (ε ^ (-(1 / 2 : ℝ))) * exp (-(1 / (64 * ε)))) := by
        linarith [dW hpbad
          (show 0 ≤ ε ^ (-(3 / 2 : ℝ)) * (2 * exp (ε ^ (-(1 / 2 : ℝ)))) by positivity)]
    _ ≤ _ := dW hgap (by positivity)
private lemma dU (n : ℕ) (hn : 10000 ≤ n) (hε : 0 < saddleScale n)
    (hεlt : saddleScale n < 1 / 65536) (hMn : cutoffMult n < n) (hmu1 : 1 ≤ dx n)
    (hinv : ∀ g, dR n (dP n g) → dv n g = dv n (dP n g) ∧ dw n g = dw n (dP n g))
    (g0 : dp n → ℕ) (dg : DecidablePred fun g : dp n → ℕ => dR n (dP n g))
    (de : ∀ g : dp n → ℕ, Decidable (dP n g = dP n g0))
    (hg0Ω : g0 ∈ dq n) (hgood : dR n (dP n g0)) :
    |(@Finset.filter _ _ de (@Finset.filter _ _ dg (dq n))).sum (dS n)| ≤
      (@Finset.filter _ _ de (@Finset.filter _ _ dg (dq n))).sum (dt n) *
      if dw n (dP n g0) = 0 ∧
          |(dv n (dP n g0) : ℝ) - dx n| ≤ saddleScale n ^ (-(15 / 16 : ℝ))
      then 8 * (12 / (exp (-21) / 2) ^ 6) * saddleScale n ^ (3 / 2 : ℝ) *
        saddleScale n ^ (1 / 16 : ℝ)
      else (12 / (exp (-21) / 2) ^ 6) * saddleScale n ^ (3 / 2 : ℝ) *
        (exp (saddleScale n * ((dv n (dP n g0) : ℝ) - dx n)) + 1) := by
  classical
  let I := dp n; let M := cutoffMult n; let ε := saddleScale n; let q := exp (-ε); let Ω := dq n
  let c0 : ℝ := exp (-21) / 2; have hc0 : 0 < c0 := by positivity
  let Csm : ℝ := 12 / c0 ^ 6; have hCsm : 0 < Csm := by positivity
  rcases dh (by omega) hε (by linarith) with ⟨hK4, h20K, hkw⟩
  let K := Nat.floor (1 / ε) + 1; let S := Icc (2 * K) (20 * K)
  have hSI : S ⊆ I := fun k hk => by
    rcases d2.mp hk with ⟨a, b⟩; dsimp only [K, ε] at a b; exact d2.mpr ⟨by omega, by omega⟩
  have hM64 : 64 ≤ M := fG (dY (by
    rw [show (1 / 65536 : ℝ) = (2 : ℝ) ^ (-(16 : ℝ)) by norm_num, ← fC eV.le]
    norm_num : (64 : ℝ) ≤ (1 / 65536) ^ (-(3 / 4 : ℝ)))
    (gn hε hεlt.le (by norm_num)))
  let h0 := dP n g0
  set Fg := @Finset.filter _ _ de (@Finset.filter _ _ dg Ω)
  let α : ℕ → ℝ := fun k => q ^ k / (1 + q ^ k)
  have hα : ∀ k ∈ S, c0 ≤ α k ∧ c0 ≤ 1 - α k := fun k hk => by
    have hhi := (hkw k hk).2; have hql : exp (-21) ≤ q ^ k := by
      simp only [q, ← ea]; exact ei.mpr (by linarith)
    have hqk1 : q ^ k ≤ 1 := eB (d3 _).le (d9.mpr (by linarith)).le
    have h1qp : 0 < 1 + q ^ k := by positivity
    refine ⟨fE (by positivity) hql h1qp (by linarith), ?_⟩
    rw [show 1 - α k = 1 / (1 + q ^ k) by simp only [α]; field_simp; ring]
    exact fE zero_le_one (e5.mpr (by norm_num)) h1qp (by linarith)
  set B := dQ n h0; have hBS : B ⊆ S := filter_subset _ _
  set ΩB : Finset (B → ℕ) := Fintype.piFinset fun _ : B => range 2
  let pB : (B → ℕ) → ℝ := fun η => univ.prod fun k : B => if η k = 1 then α k.1 else 1 - α k.1
  let sB : (B → ℕ) → ℤ := fun η => univ.sum fun k : B => ((k.1 * η k : ℕ) : ℤ)
  let st : (B → ℕ) → (I → ℕ) := fun η k => if hk : k.1 ∈ B then η ⟨k.1, hk⟩ else h0 k
  have hmem : ∀ η ∈ ΩB, st η ∈ Fg := fun η hη => by
    have hmk : dP n (st η) = h0 := funext fun k => by
      have hme : dP n (st η) k = if k.1 ∈ S ∧ st η k ≤ 1 then 0 else st η k := rfl; rw [hme]
      by_cases hkB : k.1 ∈ B
      · have := d8.mp (ep.mp hη ⟨k.1, hkB⟩)
        have h0k : h0 k = 0 := (dZ.mp hkB).2 k.2; have hsk : st η k = η ⟨k.1, hkB⟩ := dif_pos hkB
        rw [hsk, if_pos ⟨hBS hkB, by omega⟩, h0k]
      · have hsk : st η k = h0 k := dif_neg hkB
        rw [hsk]; by_cases hkS : k.1 ∈ S
        · have hne0 : h0 k ≠ 0 := fun e => hkB (dZ.mpr ⟨hkS, fun _ => e⟩)
          have h2 : ¬ h0 k ≤ 1 := fun hle => by
            have he : h0 k = if k.1 ∈ S ∧ g0 k ≤ 1 then 0 else g0 k := rfl
            by_cases hc : k.1 ∈ S ∧ g0 k ≤ 1
            · exact hne0 (he.trans (if_pos hc))
            · rw [if_neg hc] at he; exact hc ⟨hkS, he ▸ hle⟩
          exact if_neg fun c => h2 c.2
        · exact if_neg fun c => hkS c.1
    refine dZ.mpr ⟨dZ.mpr ⟨ep.mpr fun k => ?_, by rw [hmk]; exact hgood⟩, hmk⟩
    dsimp only [st]; by_cases hkB : k.1 ∈ B
    · rw [dif_pos hkB]
      have := d8.mp (ep.mp hη ⟨k.1, hkB⟩); exact d8.mpr (by omega)
    · rw [dif_neg hkB]
      have h1 : h0 k ≤ g0 k := by
        change (if k.1 ∈ S ∧ g0 k ≤ 1 then 0 else g0 k) ≤ g0 k; split_ifs; exacts [fe _, le_rfl]
      exact d8.mpr (lt_of_le_of_lt h1 (d8.mp (ep.mp hg0Ω k)))
  have hinj : ∀ a ∈ ΩB, ∀ b ∈ ΩB, st a = st b → a = b := fun a _ b _ h => funext fun k => by
    have := congr_fun h ⟨k.1, hSI (hBS k.2)⟩; dsimp only [st] at this
    rwa [dif_pos k.2, dif_pos k.2] at this
  have hsurj : ∀ g ∈ Fg, ∃ η, ∃ (_ : η ∈ ΩB), st η = g := fun g hg => by
    have hgh := (dZ.mp hg).2
    refine ⟨fun k => g ⟨k.1, hSI (hBS k.2)⟩, ep.mpr fun k => d8.mpr (by
      have hk0 : dP n g ⟨k.1, hSI (hBS k.2)⟩ = 0 := hgh ▸ (dZ.mp k.2).2 _
      change (if k.1 ∈ S ∧ g ⟨k.1, hSI (hBS k.2)⟩ ≤ 1 then 0 else g ⟨k.1, hSI (hBS k.2)⟩) = 0 at hk0
      by_cases hle : g ⟨k.1, hSI (hBS k.2)⟩ ≤ 1; · omega
      · rw [if_neg fun c => hle c.2] at hk0; omega), funext fun k => by
      dsimp only [st]; by_cases hkB : k.1 ∈ B
      · rw [dif_pos hkB]
      · rw [dif_neg hkB]; dsimp only [h0]; rw [← hgh]
        change (if k.1 ∈ S ∧ g k ≤ 1 then 0 else g k) = g k; by_cases hc : k.1 ∈ S ∧ g k ≤ 1
        · exfalso; refine hkB (dZ.mpr ⟨hc.1, fun hi => ?_⟩)
          dsimp only [h0]; rw [← hgh]; exact if_pos ⟨hc.1, hc.2⟩
        · exact if_neg hc⟩
  set wb : ℝ := (I.attach.filter fun k => k.1 ∉ B).prod (fun k => qp n k.1 (h0 k)) *
    B.prod (fun k => qp n k 0 + qp n k 1)
  have hwt_s : ∀ η ∈ ΩB, dt n (st η) = wb * pB η := fun η hη => by
    simp only [dt, wb, pB]
    rw [← prod_filter_mul_prod_filter_not I.attach (fun k => k.1 ∈ B),
      e9 ((I.attach.filter _).prod _), ez]
    refine congr_arg₂ (· * ·) (fF rfl fun k hk => by dsimp only [st]; rw [dif_neg (dZ.mp hk).2]) ?_
    rw [← prod_attach B, show (univ : Finset B) = B.attach from rfl, ← fX]
    exact prod_bij (fun k hk => (⟨k.1, (dZ.mp hk).2⟩ : B)) (fun _ _ => gp _)
      (fun a _ b _ h => Subtype.ext (show a.1 = b.1 from congr_arg (Subtype.val : B → ℕ) h))
      (fun b _ => ⟨⟨b.1, hSI (hBS b.2)⟩, dZ.mpr ⟨eG _ _, b.2⟩, Subtype.ext rfl⟩)
      fun ⟨k, _⟩ hk => by
        have hkB := (dZ.mp hk).2; have hηr := d8.mp (ep.mp hη ⟨k, hkB⟩)
        have hq0e : qp n k 0 = (tZ n k)⁻¹ := by
          unfold qp dl; rw [if_pos (fe M), eJ, pow_zero, eO]
        have hq1e : qp n k 1 = (tZ n k)⁻¹ * q ^ k := by
          unfold qp dl; rw [if_pos (by omega : 1 ≤ M), eO]
        have h01 : qp n k 0 + qp n k 1 = (tZ n k)⁻¹ * (1 + q ^ k) := by rw [hq0e, hq1e]; ring
        dsimp only [st, α]; rw [dif_pos hkB, h01]; have : 1 + q ^ k ≠ 0 := by positivity
        by_cases h1 : η ⟨k, hkB⟩ = 1
        · rw [h1, if_pos rfl, hq1e]; field_simp
        · rw [show η ⟨k, hkB⟩ = 0 by omega, if_neg (by omega), hq0e]; field_simp; ring
  have hwb : Fg.sum (dt n) = wb := by
    have hbe : Fg.sum (dt n) = ΩB.sum fun η => wb * pB η :=
      (sum_bij (fun η _ => st η) hmem hinj hsurj fun η hη => (hwt_s η hη).symm).symm
    rw [hbe, ← ed, show ΩB.sum pB = 1 from (prod_univ_sum (t := fun _ : B => range 2)
        (f := fun k r => if r = 1 then α k.1 else 1 - α k.1)).symm.trans
        (prod_eq_one fun _ _ => by simp [sum_range_succ]), eO]
  have hwb0 : 0 ≤ wb := hwb ▸ es fun g _ => dB n g
  have hWs : ∀ η ∈ ΩB, ((du n (st η) : ℕ) : ℤ) = (du n h0 : ℤ) + sB η := fun η hη => by
    have h0z : (I.attach.filter fun k => k.1 ∈ B).sum (fun k => (dl M k.1 (h0 k) : ℤ)) = 0 :=
      fI fun k hk => by
        have hk0 : h0 k = 0 := (dZ.mp (dZ.mp hk).2).2 k.2; rw [hk0]; simp [dl]
    simp only [du, sB, gz]
    rw [← fx I.attach (fun k => k.1 ∈ B), ← fx I.attach (fun k => k.1 ∈ B)
        (fun k => (dl M k.1 (h0 k) : ℤ)), h0z, gH, add_comm]
    refine congr_arg₂ (· + ·) (d5 rfl fun k hk => by dsimp only [st]; rw [dif_neg (dZ.mp hk).2]) ?_
    exact sum_bij (fun k hk => (⟨k.1, (dZ.mp hk).2⟩ : B)) (fun _ _ => gp _)
      (fun a _ b _ h => Subtype.ext (show a.1 = b.1 from congr_arg (Subtype.val : B → ℕ) h))
      (fun b _ => ⟨⟨b.1, hSI (hBS b.2)⟩, dZ.mpr ⟨eG _ _, b.2⟩, Subtype.ext rfl⟩)
      fun ⟨k, _⟩ hk => by
        have hkB := (dZ.mp hk).2; have := d8.mp (ep.mp hη ⟨k, hkB⟩)
        dsimp only [st]; rw [dif_pos hkB]; unfold dl
        rw [if_pos (show η ⟨k, hkB⟩ ≤ M by dsimp only [M] at hM64 ⊢; omega)]
  let FB : ℤ → ℝ := fun a => ΩB.sum fun η => if sB η = a then pB η else 0
  set a0 : ℤ := (n : ℤ) + dv n h0 - dw n h0 - du n h0
  set b0 : ℤ := (n : ℤ) + Nat.floor (dx n) - du n h0
  set u0 : ℝ := ε * ((dv n h0 : ℝ) - dx n - (dw n h0 : ℝ))
  have hfeq : Fg.sum (dS n) = wb * (exp u0 * FB a0 - FB b0) := by
    rw [(sum_bij (fun η _ => st η) hmem hinj hsurj fun _ _ => rfl).symm]
    simp only [FB, ed, go, ← eu]; refine d5 rfl fun η hη => ?_
    rcases hinv (st η) (dZ.mp (dZ.mp (hmem η hη)).1).2 with ⟨hR, hD⟩
    rw [(dZ.mp (hmem η hη)).2] at hR hD; have hW := hWs η hη
    have c1 : du n (st η) + dw n h0 = n + dv n h0 ↔ sB η = a0 := by
      rw [← Int.ofNat_inj]; push_cast; rw [hW]; simp only [a0]; omega
    have c2 : du n (st η) = n + Nat.floor (dx n) ↔ sB η = b0 := by
      rw [← Int.ofNat_inj]; push_cast; rw [hW]; simp only [b0]; omega
    change (if du n (st η) + dw n (st η) = n + dv n (st η)
        then dt n (st η) * exp (ε * ((dv n (st η) : ℝ) - dx n - (dw n (st η) : ℝ)))
        else 0) - (if du n (st η) = n + Nat.floor (dx n) then dt n (st η) else 0) = _
    dsimp only [u0, h0] at c1 c2 hR hD ⊢
    rw [hR, hD, hwt_s η hη, if_congr c1 rfl rfl, if_congr c2 rfl rfl]; split_ifs <;> ring
  rcases cP (by omega : 1 ≤ K) hc0 B hBS (show (S \ B).card ≤ K from hgood.2) α
    (fun k hk => (hα k (hBS hk)).1) (fun k hk => (hα k (hBS hk)).2) with ⟨hFu, hFl⟩
  have hKg : 1 / ε ≤ (K : ℝ) := by simp only [K]; push_cast; exact (eN _).le
  have hK32 : ((K : ℝ) ^ (3 : ℕ)) ^ (-(1 / 2 : ℝ)) ≤ ε ^ (3 / 2 : ℝ) := by
    rw [← eW (K : ℝ), ← fC (ef K),
      show ((3 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
      show ε ^ (3 / 2 : ℝ) = (1 / ε) ^ (-(3 / 2 : ℝ)) by
        rw [one_div, inv_rpow hε.le, gd hε.le, inv_inv]]
    exact gn (by positivity) hKg (by norm_num)
  have hK3 : 1 / (K : ℝ) ^ 3 ≤ ε ^ 3 := dY (eD (by positivity) (d4 (by positivity) hKg 3))
    (by field_simp; exact le_rfl)
  have hF0 : ∀ a, 0 ≤ FB a := fun _ => es fun _ _ => by
    split_ifs
    · exact gf fun k _ => by
        split_ifs <;> linarith [hc0, (hα k.1 (hBS k.2)).1, (hα k.1 (hBS k.2)).2]
    · exact le_rfl
  have hFle : ∀ a, FB a ≤ Csm * ε ^ (3 / 2 : ℝ) := fun a =>
    dY (hFu a) (dW hK32 hCsm.le)
  change |Fg.sum (dS n)| ≤ Fg.sum (dt n) * _; rw [hfeq, hwb, fs, d6 hwb0]; refine dW ?_ hwb0
  split_ifs with hgf
  · rcases hgf with ⟨hD0, hRb⟩
    have hua : |u0| ≤ ε ^ (1 / 16 : ℝ) := by
      dsimp only [u0, h0, ε]; rw [hD0, Nat.cast_zero, sub_zero, fs, eR hε]
      calc saddleScale n * |(dv n (dP n g0) : ℝ) - dx n|
          ≤ saddleScale n ^ (1 : ℝ) * saddleScale n ^ (-(15 / 16 : ℝ)) := by
            rw [rpow_one]; exact dW hRb hε.le
        _ = saddleScale n ^ (1 / 16 : ℝ) := by rw [← eZ hε]; norm_num
    have hu1 : |u0| ≤ 1 := dY hua (rpow_le_one hε.le (by linarith) (by norm_num))
    have heu : exp u0 ≤ 3 := dY (ei.mpr (dY (le_abs_self u0) hu1))
      (exp_one_lt_d9.le.trans (by norm_num))
    have hes : |exp u0 - 1| ≤ 2 * ε ^ (1 / 16 : ℝ) := dY (by
      by_cases hp : 0 ≤ u0
      · have h1 : u0 ≤ 1 := by rwa [d6 hp] at hu1
        rw [d6 (eE.mpr (one_le_exp hp)), d6 hp]
        linarith [db hp h1,
          show u0 ^ 2 ≤ u0 by rw [sq]; exact eo hp h1]
      · rw [gC (sub_nonpos.mpr (e5.mpr (by linarith))), gC (by linarith)]
        linarith [eg u0]) (dW hua eV.le)
    have hab : |(a0 : ℝ) - (b0 : ℝ)| ≤ 2 * ε ^ (-(15 / 16 : ℝ)) := by
      rw [show (a0 : ℝ) - (b0 : ℝ) =
        ((dv n h0 : ℝ) - dx n) + (dx n - Nat.floor (dx n)) by
        dsimp only [a0, b0, h0]; rw [hD0]; push_cast; ring]
      linarith [e7 ((dv n h0 : ℝ) - dx n) (dx n - Nat.floor (dx n)),
        show |dx n - (Nat.floor (dx n) : ℝ)| ≤ 1 by
          rw [d6 (eE.mpr (fA (by linarith)))]
          linarith [eN (dx n)],
        eU hε (by linarith) (by norm_num : -(15 / 16 : ℝ) ≤ 0)]
    have hlip : |FB a0 - FB b0| ≤ 2 * Csm * ε ^ (3 / 2 : ℝ) * ε ^ (1 / 16 : ℝ) := by
      calc |FB a0 - FB b0| ≤ Csm * |(a0 : ℝ) - (b0 : ℝ)| * (1 / (K : ℝ) ^ 3) := by
            rw [mul_one_div]; exact hFl a0 b0
        _ ≤ Csm * (2 * ε ^ (-(15 / 16 : ℝ))) * ε ^ 3 := em
            (dW hab hCsm.le) hK3 (by positivity) (by positivity)
        _ = 2 * Csm * ε ^ (3 / 2 : ℝ) * ε ^ (9 / 16 : ℝ) := by
            rw [show ε ^ 3 = ε ^ (3 : ℝ) by norm_cast,
              show Csm * (2 * ε ^ (-(15 / 16 : ℝ))) * ε ^ (3 : ℝ) =
                2 * Csm * (ε ^ (-(15 / 16 : ℝ)) * ε ^ (3 : ℝ)) by ring,
              ← eZ hε, ez (2 * Csm), ← eZ hε]; norm_num
        _ ≤ _ := dW
            (fc hε (by linarith) (by norm_num)) (by positivity)
    rw [show exp u0 * FB a0 - FB b0 = exp u0 * (FB a0 - FB b0) + (exp u0 - 1) * FB b0 by ring]
    refine dY (e7 _ _) ?_
    rw [fs, fs, eR (d3 u0), d6 (hF0 b0)]
    linarith [em heu hlip (fu _) (by positivity), em hes (hFle b0) (hF0 b0) (by positivity)]
  · refine dY (abs_sub _ _) ?_
    rw [d6 (d7 (d3 _).le (hF0 a0)), d6 (hF0 b0)]
    have heu0 : exp u0 ≤ exp (ε * ((dv n h0 : ℝ) - dx n)) := ei.mpr (by
      dsimp only [u0]
      exact dW (by linarith [show (0 : ℝ) ≤ (dw n h0 : ℝ) from ef _]) hε.le)
    linarith [em heu0 (hFle a0) (hF0 a0) (d3 _).le, hFle b0]
private lemma dV :
    Tendsto (fun n : ℕ => saddleScale n ^ (-(3 / 2 : ℝ)) * exp (-(saddleScale n * dx n)) *
      |dy n - exp (saddleScale n * dx n) * dz n|) atTop (nhds 0) := by
  set c0 : ℝ := exp (-21) / 2; have hc0 : 0 < c0 := by positivity
  set Csm : ℝ := 12 / c0 ^ 6; have hCsm : 0 < Csm := by positivity
  rcases dN with ⟨hmgf_ev, hcheb_t, hdel_t⟩
  have htexp : Tendsto (fun n : ℕ =>
      4 * saddleScale n ^ (-(3 / 2 : ℝ)) * exp (-(1 / (128 * saddleScale n)))) atTop (nhds 0) := by
    have ht : Tendsto (fun n : ℕ => 1 / (128 * saddleScale n)) atTop atTop := by
      simp only [saddleScale, show ∀ x : ℝ, 1 / (128 * (π / x)) =
        (1 / (128 * π)) * x from fun _ => by field_simp]
      exact Tendsto.const_mul_atTop (by positivity) (tendsto_sqrt_atTop.comp
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6) en))
    refine eb ?_ (by
      simpa only [Function.comp_def, eJ] using ((eF 2).comp ht).const_mul (4 * 128 ^ 2))
    filter_upwards [c4, c3.eventually (gt_mem_nhds gE)] with n hε hε1
    rw [ey (by positivity)]
    have hle : saddleScale n ^ (-(3 / 2 : ℝ)) ≤ 128 ^ 2 * (1 / (128 * saddleScale n)) ^ 2 :=
      dY (fc hε hε1.le (by norm_num : -(2 : ℝ) ≤ -(3 / 2)))
        (by rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, gd hε.le, eW]; field_simp; exact le_rfl)
    have hm4 := dX (dW hle (by norm_num : (0 : ℝ) ≤ 4)) (d3 (-(1 / (128 * saddleScale n)))).le
    exact hm4.trans (by linarith)
  have hcd0 := hcheb_t.add hdel_t; rw [e6] at hcd0
  have hbsq := ((continuous_sqrt.tendsto 0).comp hcd0).const_mul (Csm * sqrt 8)
  simp only [sqrt_zero, eJ] at hbsq
  refine eb ?_ (by simpa only [e6, eJ] using
    (htexp.add ((c7 (by norm_num : (0 : ℝ) < 1 / 16)).const_mul (8 * Csm))).add hbsq)
  filter_upwards [d1 10000, c4, c3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 65536)),
    dF, dG.2.2, hmgf_ev, dT] with
    n hn hε hεlt ⟨hMn, _, _, hzb⟩ ⟨hmu1, _⟩ hmgf hsbad
  set I := dp n; set M := cutoffMult n; set ε := saddleScale n; set Ω := dq n
  let term := dS n
  have hws : Ω.sum (dt n) = 1 := by
    simpa using (dC n fun _ _ => 1).trans (prod_eq_one fun k hk =>
      by simpa using (hzb k hk).2.1)
  have hrew : exp (-(ε * dx n)) * |dy n - exp (ε * dx n) * dz n| = |Ω.sum term| := by
    rw [← eR (d3 (-(ε * dx n))), ← fs, go, ← ez, ← eP, fJ, fm, eY]
    simp only [dy, dz, ed, term, dS, eu, Ω, ε]; congr 2; exact d5 rfl fun g _ => by
      split_ifs; · rw [← ez, e9 (exp _), ez, ← eP]; congr 2; ring
      · simp
  rw [ey (by positivity), ez, hrew]
  set K := Nat.floor (1 / ε) + 1; set S := Icc (2 * K) (20 * K)
  have hM64 : 64 ≤ M := fG (dY (by
    rw [show (1 / 65536 : ℝ) = (2 : ℝ) ^ (-(16 : ℝ)) by norm_num, ← fC eV.le]; norm_num :
      (64 : ℝ) ≤ (1 / 65536) ^ (-(3 / 4 : ℝ))) (gn hε hεlt.le (by norm_num)))
  let mask := dP n; let good := dR n
  classical
  rw [← fx Ω (fun g => good (mask g))]; refine dY (dW (e7 _ _) (by positivity)) ?_
  rw [gu, add_comm (ε ^ (-(3 / 2 : ℝ)) * |(Ω.filter _).sum _|), add_assoc]; refine eM (hsbad _) ?_
  · set Ωg := Ω.filter fun g => good (mask g); set H := Ωg.image mask
    let gF : (I → ℕ) → Prop := fun h => dw n h = 0 ∧ |(dv n h : ℝ) - dx n| ≤ ε ^ (-(15 / 16 : ℝ))
    have hinv0 : ∀ g, good (mask g) →
        dv n g = dv n (mask g) ∧ dw n g = dw n (mask g) := fun g hgg => by
      rcases hgg with ⟨⟨k1, hk1S, hk1v⟩, _⟩; have hk1g : g k1 = 1 := by
        change (if k1.1 ∈ S ∧ g k1 ≤ 1 then 0 else g k1) = 1 at hk1v
        rwa [if_neg fun c => hk1S c.1] at hk1v
      have hex : ∀ m, 2 ≤ m → ((∃ k, g k = m) ↔ (∃ k, mask g k = m)) := fun m hm =>
        ⟨fun ⟨k, e⟩ => ⟨k, by
          change (if k.1 ∈ S ∧ g k ≤ 1 then 0 else g k) = m
          rw [if_neg (by rintro ⟨_, h⟩; omega)]; exact e⟩,
         fun ⟨k, e⟩ => ⟨k, by
          change (if k.1 ∈ S ∧ g k ≤ 1 then 0 else g k) = m at e; by_cases hc : k.1 ∈ S ∧ g k ≤ 1
          · rw [if_pos hc] at e; omega
          · rwa [if_neg hc] at e⟩⟩
      refine ⟨d5 rfl fun m hm => by
        by_cases h1 : m = 1
        · subst h1; rw [if_pos ⟨k1, hk1g⟩, if_pos ⟨k1, hk1v⟩]
        · exact if_congr (hex m (by have := (d2.mp hm).1; omega)) rfl rfl, ?_⟩
      have hmf : ((I.attach.image g).filter (1 ≤ ·)).filter (M < ·) =
          ((I.attach.image (mask g)).filter (1 ≤ ·)).filter (M < ·) := by
        ext m; simp only [dZ, gT, eG, true_and]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨(hex m (by omega)).mp a, b⟩, c⟩,
               fun ⟨⟨a, b⟩, c⟩ => ⟨⟨(hex m (by omega)).mpr a, b⟩, c⟩⟩
      simp only [dw]; change (((I.attach.image g).filter (1 ≤ ·)).filter (M < ·)).sum _ = _
      rw [hmf]; refine d5 rfl fun m hm =>
        congr_arg (fun s : Finset I => m * (s.card - 1)) ?_
      have := (dZ.mp hm).2; ext k; simp only [dZ, eG, true_and]
      change g k = m ↔ (if k.1 ∈ S ∧ g k ≤ 1 then 0 else g k) = m
      exact ⟨fun e => by rw [if_neg (by rintro ⟨_, h⟩; omega)]; exact e, fun e => by
        by_cases hc : k.1 ∈ S ∧ g k ≤ 1; · rw [if_pos hc] at e; omega
        · rwa [if_neg hc] at e⟩
    have hinv : ∀ g ∈ Ωg, dv n g = dv n (mask g) ∧ dw n g = dw n (mask g) :=
      fun g hg => hinv0 g (dZ.mp hg).2
    have hfib : ∀ h ∈ H, |(Ωg.filter fun g => mask g = h).sum term| ≤
        (Ωg.filter fun g => mask g = h).sum (dt n) *
          if gF h then 8 * Csm * ε ^ (3 / 2 : ℝ) * ε ^ (1 / 16 : ℝ)
          else Csm * ε ^ (3 / 2 : ℝ) * (exp (ε * ((dv n h : ℝ) - dx n)) + 1) :=
      fun h hh => by
        rcases gT.mp hh with ⟨g0, hg0, rfl⟩; rcases dZ.mp hg0 with ⟨hg0Ω, hgood⟩
        exact dU n hn hε hεlt hMn hmu1 hinv0 g0 _ _ hg0Ω hgood
    have h1 : |Ωg.sum term| ≤ 8 * Csm * ε ^ (3 / 2 : ℝ) * ε ^ (1 / 16 : ℝ) +
        Csm * ε ^ (3 / 2 : ℝ) * Ω.sum (fun g => if ¬ gF g
          then dt n g * (exp (ε * ((dv n g : ℝ) - dx n)) + 1) else 0) := by
      rw [← sum_fiberwise_of_maps_to (s := Ωg) (t := H) (g := mask) fun _ hg =>
        mem_image_of_mem mask hg]
      refine dY (fK _ _) (dY (ee hfib) ?_)
      clear hfib
      have hr2 : H.sum (fun h => (Ωg.filter fun g => mask g = h).sum (dt n) *
          if gF h then 8 * Csm * ε ^ (3 / 2 : ℝ) * ε ^ (1 / 16 : ℝ)
          else Csm * ε ^ (3 / 2 : ℝ) * (exp (ε * ((dv n h : ℝ) - dx n)) + 1)) =
          Ωg.sum (fun g => dt n g * if gF g then 8 * Csm * ε ^ (3 / 2 : ℝ) * ε ^ (1 / 16 : ℝ)
            else Csm * ε ^ (3 / 2 : ℝ) * (exp (ε * ((dv n g : ℝ) - dx n)) + 1)) := by
        rw [← sum_fiberwise_of_maps_to (s := Ωg) (t := H) (g := mask) fun _ hg =>
          mem_image_of_mem mask hg]
        refine d5 rfl fun h _ => ?_; rw [gr]; refine d5 rfl fun g hg => ?_
        rcases dZ.mp hg with ⟨hg1, hgh⟩; rcases hinv g hg1 with ⟨hR, hD⟩; rw [hgh] at hR hD
        rw [if_congr (show gF g ↔ gF h by simp only [gF, hR, hD]) rfl rfl, hR]
      rw [hr2]; clear hr2 hinv
      refine dY (show _ ≤ 8 * Csm * ε ^ (3 / 2 : ℝ) * ε ^ (1 / 16 : ℝ) * Ωg.sum (dt n) +
          Csm * ε ^ (3 / 2 : ℝ) * Ωg.sum (fun g => if ¬ gF g
            then dt n g * (exp (ε * ((dv n g : ℝ) - dx n)) + 1) else 0) by
        rw [ed, ed, ← el]; refine ee fun g _ => ?_
        have hw := dB n g; by_cases h : gF g
        · rw [if_pos h, if_neg (not_not.mpr h), eJ, e6, e9]
        · rw [if_neg h, if_pos h]
          exact le_add_of_nonneg_of_le (by positivity) (by linarith))
        (eM (eo (by positivity) (dY (eT (filter_subset _ _) fun g _ _ => dB n g) hws.le))
          (dW (eT (filter_subset _ _)
            fun g _ _ => by
              by_cases hng : gF g
              · rw [if_neg (not_not.mpr hng)]
              · rw [if_pos hng]; exact d7 (dB n g) (by positivity))
            (by positivity)))
    clear hfib hinv hinv0 hrew
    have hcanc : ε ^ (-(3 / 2 : ℝ)) * ε ^ (3 / 2 : ℝ) = 1 := by rw [← eZ hε]; norm_num
    refine dY (dW h1 (by positivity)) ?_
    set Wb := Ω.sum fun g => if ¬ gF g then dt n g * (exp (ε * ((dv n g : ℝ) - dx n)) + 1) else 0
    rw [show ε ^ (-(3 / 2 : ℝ)) * (8 * Csm * ε ^ (3 / 2 : ℝ) * ε ^ (1 / 16 : ℝ) +
        Csm * ε ^ (3 / 2 : ℝ) * Wb) =
      8 * Csm * ε ^ (1 / 16 : ℝ) * (ε ^ (-(3 / 2 : ℝ)) * ε ^ (3 / 2 : ℝ)) +
        Csm * (ε ^ (-(3 / 2 : ℝ)) * ε ^ (3 / 2 : ℝ)) * Wb by ring, hcanc, eO, eO]
    refine eM le_rfl ?_; clear h1 hcanc
    have hcs : Wb ≤ sqrt (Ω.sum fun g => if ¬ gF g then dt n g else 0) *
        sqrt (Ω.sum fun g => dt n g * (exp (ε * ((dv n g : ℝ) - dx n)) + 1) ^ 2) := by
      let f1 : (I → ℕ) → ℝ := fun g => if ¬ gF g then sqrt (dt n g) else 0
      let f2 : (I → ℕ) → ℝ := fun g => sqrt (dt n g) * (exp (ε * ((dv n g : ℝ) - dx n)) + 1)
      have hwb0 : 0 ≤ Ω.sum fun g => f1 g * f2 g := es fun g _ => d7
          (by dsimp only [f1]; by_cases h : gF g <;> simp [h, sqrt_nonneg])
          (d7 (gM _) (by positivity))
      have h0 := fZ (sum_mul_sq_le_sq_mul_sq Ω f1 f2); rw [gY hwb0, gQ (es fun _ _ => ew _)] at h0
      have e1 : Ω.sum (fun g => f1 g * f2 g) = Wb := d5 rfl fun g _ => by
        dsimp only [f1, f2]; by_cases h : gF g
        · rw [if_neg (not_not.mpr h), if_neg (not_not.mpr h), zero_mul]
        · rw [if_pos h, if_pos h, ← ez, mul_self_sqrt (dB n g)]
      have e2 : Ω.sum (fun g => f1 g ^ 2) = Ω.sum (fun g => if ¬ gF g then dt n g else 0) :=
        d5 rfl fun g _ => by
          dsimp only [f1]; by_cases h : gF g
          · rw [if_neg (not_not.mpr h), if_neg (not_not.mpr h)]; norm_num
          · rw [if_pos h, if_pos h, fT (dB n g)]
      have e3 : Ω.sum (fun g => f2 g ^ 2) =
          Ω.sum (fun g => dt n g * (exp (ε * ((dv n g : ℝ) - dx n)) + 1) ^ 2) :=
        d5 rfl fun g _ => by dsimp only [f2]; rw [f3, fT (dB n g)]
      rwa [e1, e2, e3] at h0
    have h2 : Ω.sum (fun g => dt n g * (exp (ε * ((dv n g : ℝ) - dx n)) + 1) ^ 2) ≤ 8 := by
      refine dY (ee fun g _ => dW
        (show _ ≤ 2 * exp (2 * ε * ((dv n g : ℝ) - dx n)) + 2 by
          linarith [ew (exp (ε * ((dv n g : ℝ) - dx n)) - 1),
            show exp (ε * ((dv n g : ℝ) - dx n)) ^ 2 =
              exp (2 * ε * ((dv n g : ℝ) - dx n)) by
              rw [← ea]; congr 1; ring]) (dB n g)) ?_
      rw [show Ω.sum (fun g => dt n g * (2 * exp (2 * ε * ((dv n g : ℝ) - dx n)) + 2)) =
        2 * Ω.sum (fun g => dt n g * exp (2 * ε * ((dv n g : ℝ) - dx n))) +
          2 * Ω.sum (dt n) by
        rw [ed, ed, ← el]; exact d5 rfl fun _ _ => by ring]
      linarith
    have h1s : Ω.sum (fun g => if ¬ gF g then dt n g else 0) ≤ Ω.sum (fun g =>
          if ε ^ (-(15 / 16 : ℝ)) < |(dv n g : ℝ) - dx n| then dt n g else 0) +
        Ω.sum (fun g => if dw n g ≠ 0 then dt n g else 0) := by
      rw [← el]; refine ee fun g _ => ?_; have hw := dB n g
      by_cases hng : gF g
      · rw [if_neg (not_not.mpr hng)]
        exact add_nonneg (by split_ifs; exacts [hw, le_rfl]) (by split_ifs; exacts [hw, le_rfl])
      · rw [if_pos hng]
        by_cases ha : ε ^ (-(15 / 16 : ℝ)) < |(dv n g : ℝ) - dx n|
        · rw [if_pos ha]; exact le_add_of_nonneg_right (by split_ifs; exacts [hw, le_rfl])
        · have hb : dw n g ≠ 0 := fun e => hng ⟨e, le_of_not_gt ha⟩
          rw [if_neg ha, if_pos hb, gH]
    set S12 := Ω.sum (fun g =>
        if ε ^ (-(15 / 16 : ℝ)) < |(dv n g : ℝ) - dx n| then dt n g else 0) +
      Ω.sum (fun g => if dw n g ≠ 0 then dt n g else 0)
    calc Csm * Wb ≤ Csm * (sqrt S12 * sqrt 8) := dW
          (hcs.trans (em (fZ h1s) (fZ h2) (gM _) (gM _))) hCsm.le
      _ = Csm * sqrt 8 * sqrt S12 := by ring

/-- Asymptotic formula for the reduced-weight unit-free partition count `atilde(n)`:
`atilde(n) ~ (sqrt(pi)*exp(3*(1 - gamma)/2) / (4 * 2^(1/4) * 3^(3/4))) * exp(pi*sqrt(2*n/3)) /
  n^(5/4)`
as `n -> infinity`, which by `linear_regime_subcritical_and_critical` also gives the `b -> infinity`
asymptotic of the stabilized critical values `lim_{n -> infinity} a_{1, b}(n) = atilde(b)`. -/
theorem reducedCoreCount_asymptotic :
    Filter.Tendsto (fun n : ℕ => (reducedCoreCount n : ℝ) / a403226Asymptotic n)
      Filter.atTop (nhds 1) := by
  have hrep : ∀ᶠ n : ℕ in atTop, exp (-(n : ℝ) * saddleScale n) * (reducedCoreCount n : ℝ) =
      ((dp n).prod (tZ n)) * dy n := by
    filter_upwards [d1 1, dF] with n _ ⟨_, _, _, hzb⟩
    set I := dp n; set ε := saddleScale n
    let Wt : (I → ℕ) → ℕ := fun g =>
      I.attach.sum (fun k => k.1 * g k) - ((I.attach.image g).filter (1 ≤ ·)).sum id
    have hbij : reducedCoreCount n = ((dq n).filter fun g => Wt g = n).card := by
      rw [reducedCoreCount, ← card_sigma]
      refine card_bij (fun (x : Σ m, Nat.Partition m) _ (k : I) =>
        Multiset.count k.1 x.2.parts) ?_ ?_ ?_
      · rintro ⟨m, p⟩ hx; rcases (dZ.mp (mem_sigma.mp hx).2).2 with ⟨h1, hrw⟩
        have hsw := hrw ▸ ay h1; have hsub : p.parts.toFinset ⊆ I := fun k hk => by
          have hkm := ek.mp hk; have := dY (Nat.le_mul_of_pos_left (k - 1) (fq.mpr hkm))
            (dY (single_le_sum (f := fun j => Multiset.count j p.parts * (j - 1))
              (fun _ _ => fe _) hk) hsw)
          exact d2.mpr ⟨aj h1 hkm, by omega⟩
        refine dZ.mpr ⟨ep.mpr fun ⟨k, hk⟩ => d8.mpr ?_, ?_⟩
        · by_cases hkm : k ∈ p.parts.toFinset
          · have := (d2.mp hk).1
            have := dY (Nat.le_mul_of_pos_right (Multiset.count k p.parts) (by omega : 0 < k - 1))
              (dY (single_le_sum (f := fun j => Multiset.count j p.parts * (j - 1))
              (fun _ _ => fe _) hkm) hsw)
            dsimp only; omega
          · rw [e8.mpr (mt ek.mpr hkm)]; omega
        · have hs1 : I.attach.sum (fun k => k.1 * Multiset.count k.1 p.parts) = m := by
            rw [sum_attach I (fun k => k * Multiset.count k p.parts),
              ← sum_subset hsub (fun k _ hk => by
              rw [e8.mpr (mt ek.mpr hk), eJ]),
            ]
            refine Eq.trans (d5 rfl fun _ _ => Nat.mul_comm _ _) ?_
            rw [← af, p.parts_sum]
          have hms : (I.attach.image fun k : I => Multiset.count k.1 p.parts).filter (1 ≤ ·) =
              distinctMultSet p := by
            ext r; simp only [dZ, gT, eG, true_and, aa]
            exact ⟨fun ⟨⟨⟨k, _⟩, e⟩, hr⟩ => ⟨hr, k, e⟩, fun ⟨hr, k, e⟩ =>
              ⟨⟨⟨k, hsub (ek.mpr (fq.mp (by omega)))⟩, e⟩, hr⟩⟩
          simp only [Wt, hs1, hms]; simp only [reducedWeight, distinctMultSum, id] at hrw ⊢
          exact hrw
      · rintro ⟨m1, p1⟩ h1 ⟨m2, p2⟩ h2 heq
        have hz : ∀ {m} (p : Nat.Partition m), 1 ∉ p.parts → reducedWeight p = n → ∀ k ∉ I,
            Multiset.count k p.parts = 0 := fun p hp hpr k hk =>
              e8.mpr fun hkm => hk (by
          have := dY (Nat.le_mul_of_pos_left (k - 1) (fq.mpr hkm))
            (dY (single_le_sum (f := fun j => Multiset.count j p.parts * (j - 1))
              (fun _ _ => fe _) (ek.mpr hkm))
              ((ay hp).trans (by rw [hpr])))
          exact d2.mpr ⟨aj hp hkm, by omega⟩)
        rcases (dZ.mp (mem_sigma.mp h1).2).2 with ⟨a1, b1⟩
        rcases (dZ.mp (mem_sigma.mp h2).2).2 with ⟨a2, b2⟩
        have hpe : p1.parts = p2.parts := Multiset.ext.mpr fun k =>
          if hk : k ∈ I then congr_fun heq ⟨k, hk⟩ else by rw [hz p1 a1 b1 k hk, hz p2 a2 b2 k hk]
        have : m1 = m2 := by rw [← p1.parts_sum, hpe, p2.parts_sum]
        subst this; exact congr_arg _ (Nat.Partition.ext hpe)
      · intro g hg; have hW := (dZ.mp hg).2
        let ms : Multiset ℕ := I.attach.sum (fun k => Multiset.replicate (g k) k.1)
        have hcnt : ∀ k, Multiset.count k ms = if hk : k ∈ I then g ⟨k, hk⟩ else 0 := fun k => by
          simp only [ms, Multiset.count_sum']; by_cases hk : k ∈ I
          · rw [dif_pos hk, ← fS I.attach _ (eG I ⟨k, hk⟩),
              Multiset.count_replicate_self, fI fun j hj => by
                rw [gD, if_neg (fun e => (ne_of_mem_erase hj) (Subtype.ext e))], e6]
          · rw [dif_neg hk]; exact fI fun j _ => by
              rw [gD, if_neg (fun (e : j.1 = k) => hk (e ▸ j.2))]
        let p : Nat.Partition ms.sum := ⟨ms, fun {k} hk => by
          have hc := fq.mpr hk; rw [hcnt k] at hc; split_ifs at hc with hki
          · have := (d2.mp hki).1; omega
          · omega, rfl⟩
        have h1 : 1 ∉ p.parts := fun hm => by
          have hc := fq.mpr hm
          rw [show p.parts = ms from rfl, hcnt 1, dif_neg (by simp [I, dp])] at hc; omega
        have hse : ms.sum = I.attach.sum (fun k => k.1 * g k) := by
          simp only [ms, Multiset.sum_sum, f9, fb]; exact d5 rfl fun _ _ => Nat.mul_comm _ _
        have hme : distinctMultSet p = (I.attach.image g).filter (1 ≤ ·) := by
          ext r; simp only [aa, p, dZ, gT, eG, true_and]
          refine ⟨fun ⟨hr, k, e⟩ => ⟨?_, hr⟩,
            fun ⟨⟨k, e⟩, hr⟩ => ⟨hr, k.1, by simp [hcnt k.1, k.2, e]⟩⟩
          rw [hcnt k] at e; by_cases hki : k ∈ I
          · rw [dif_pos hki] at e; exact ⟨⟨k, hki⟩, e⟩
          · rw [dif_neg hki] at e; omega
        have hrw : reducedWeight p = n := by
          simp only [reducedWeight, distinctMultSum, hme, p, hse]; exact hW
        have hsz : ms.sum ≤ 2 * n := by
          have := aw h1; rw [hrw] at this; exact this
        exact ⟨⟨ms.sum, p⟩, mem_sigma.mpr ⟨d8.mpr (by dsimp only; omega),
          dZ.mpr ⟨gp _, h1, hrw⟩⟩, funext fun k => by simp [p, hcnt k.1, k.2]⟩
    rw [hbij, card_filter, gz, ed, dy, ed]; refine d5 rfl fun g _ => ?_
    have hdwi : Wt g + dv n g = du n g + dw n g := (dn n (cutoffMult n) g).1
    have hiff : Wt g = n ↔ du n g + dw n g = n + dv n g := ⟨fun _ => by omega, fun _ => by omega⟩
    by_cases h : du n g + dw n g = n + dv n g
    · rw [if_pos (hiff.mpr h), if_pos h, fB, eO, ← ez]
      have hzp : I.prod (tZ n) * dt n g = exp (-(du n g : ℝ) * ε) := by
        have hwt : dt n g = (I.prod (tZ n))⁻¹ * exp (-ε) ^ du n g := by
          unfold dt qp du
          rw [fX, prod_inv_distrib, prod_attach I (tZ n), Finset.prod_pow_eq_pow_sum]
        rw [hwt, ← ez, mul_inv_cancel₀ (prod_ne_zero_iff.mpr fun k hk =>
          (fD zero_lt_one (hzb k hk).1).ne'), eY, ← ea]
        change exp ((du n g : ℝ) * -ε) = _; congr 1; ring
      rw [hzp, ← eP]; congr 1
      linarith [congr_arg (· * ε) (show (du n g : ℝ) + dw n g = n + dv n g by exact_mod_cast h)]
    · rw [if_neg (mt hiff.mp h), if_neg h]; simp
  set cJ := sqrt 3 / (π * sqrt (2 * π)); have hcJ : 0 < cJ := by positivity
  have hJl : Tendsto (fun n : ℕ =>
      saddleScale n ^ (-(3 / 2 : ℝ)) * exp (-(saddleScale n * dx n)) * dy n) atTop (nhds cJ) :=
        by
    rw [← gb]; refine eb ?_
      (by simpa only [e6, abs_zero] using dV.add (gb.mpr dM).abs)
    filter_upwards [c4] with n hε
    have he : exp (-(saddleScale n * dx n)) * exp (saddleScale n * dx n) = 1 := by
      rw [← eP, fJ, fm]
    rw [fl, show saddleScale n ^ (-(3 / 2 : ℝ)) * exp (-(saddleScale n * dx n)) * dy n - cJ =
      saddleScale n ^ (-(3 / 2 : ℝ)) * exp (-(saddleScale n * dx n)) *
        (dy n - exp (saddleScale n * dx n) * dz n) + (saddleScale n ^ (-(3 / 2 : ℝ)) *
          dz n - cJ) by
      linarith [congr_arg (· * (saddleScale n ^ (-(3 / 2 : ℝ)) * dz n)) he]]
    refine dY (e7 _ _) (eM ?_ (le_refl _))
    rw [fs, d6 (by positivity)]
  have h1q : Tendsto (fun n : ℕ => log ((1 - exp (-saddleScale n)) /
    saddleScale n)) atTop (nhds 0) := by
    have hd : HasDerivAt (fun x : ℝ => 1 - exp (-x)) 1 0 :=
      ((gL (0 : ℝ) (1 : ℝ)).sub ((f5 (0 : ℝ)).exp)).congr_deriv (by norm_num)
    have hs : Tendsto (fun x : ℝ => (1 - exp (-x)) / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      simpa [div_eq_inv_mul] using hd.tendsto_slope_zero
    have hlg := (continuousAt_log one_ne_zero).tendsto.comp (hs.comp (tendsto_nhdsWithin_iff.mpr
      ⟨c3, by filter_upwards [c4] with _ h; exact h.ne'⟩))
    simpa only [log_one, Function.comp_def] using hlg
  rcases dG with ⟨hZlog, hmud, _⟩
  set L0 := 3 * (1 - eulerMascheroniConstant) / 2 - log (2 * π) / 2 + log cJ
  have hlt := (((((hZlog.neg.add (bx (· + 1)
    (ff Nat.le_succ))).add dual_euler_mascheroni_saddle_limit.2.2).add hmud).add
    h1q).add ((continuousAt_log hcJ.ne').tendsto.comp hJl)).sub_const (log (2 * π) / 2)
  rw [show -0 + 0 + 3 * (1 - eulerMascheroniConstant) / 2 + 0 + 0 + log cJ - log (2 * π) / 2 = L0
    by simp only [L0]; ring] at hlt
  have hconst : exp L0 * (π ^ (5 / 2 : ℝ) / (6 : ℝ) ^ (5 / 4 : ℝ)) = jovovicConstant := by
    simp only [L0, jovovicConstant]; rw [eP, exp_sub, exp_log hcJ,
      show exp (log (2 * π) / 2) = sqrt (2 * π) by
        rw [fN, rpow_def_of_pos (by positivity)]; congr 1; ring]; simp only [cJ]
    rw [show π ^ (5 / 2 : ℝ) = π ^ 2 * sqrt π by
        rw [fN, show π ^ 2 = π ^ (2 : ℝ) by norm_cast, ← eZ f0]; norm_num,
      show (6 : ℝ) ^ (5 / 4 : ℝ) = (2 : ℝ) ^ (5 / 4 : ℝ) * (sqrt 3 * (3 : ℝ) ^ (3 / 4 : ℝ)) by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_rpow eV.le (by norm_num), fN,
          ← eZ (by norm_num)]; norm_num,
      show 4 * (2 : ℝ) ^ (1 / 4 : ℝ) = 2 * (2 : ℝ) ^ (5 / 4 : ℝ) by
        rw [show (2 : ℝ) ^ (5 / 4 : ℝ) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) by
          rw [← eZ eV]; norm_num, rpow_one]; ring]
    have : sqrt 3 ≠ 0 := by positivity
    have : sqrt (2 * π) ≠ 0 := by positivity
    have : (2 : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := by positivity
    have : (3 : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := by positivity
    field_simp; rw [fT (by positivity : 0 ≤ 2 * π)]
  have hfin := ((continuous_exp.continuousAt.tendsto.comp hlt).mul_const
    (π ^ (5 / 2 : ℝ) / (6 : ℝ) ^ (5 / 4 : ℝ))).div_const jovovicConstant
  rw [hconst, div_self (by unfold jovovicConstant; positivity)] at hfin
  refine hfin.congr' ?_
  filter_upwards [d1 10, c4, c3.eventually (gt_mem_nhds gE),
    dF, hrep, hJl.eventually (lt_mem_nhds (half_lt_self hcJ))] with n _ hε hε1 ⟨_, _, _,
      hzb⟩ hrepn hJp
  set ε := saddleScale n; set q := exp (-ε); set I := dp n; have hq1 : q < 1 := d9.mpr (by linarith)
  have hJ0 : 0 < dy n := pos_of_mul_pos_right (lt_trans (gm hcJ) hJp) (by positivity)
  have hsid : -(I.sum fun k => log (partPartitionFn n k) - log (tZ n k)) +
      ((Icc 1 (n + 1)).sum (fun k => -log (1 - q ^ k)) - (π ^ 2 / (6 * ε) + log (ε / (2 *
        π)) / 2)) +
      (upperTailLogFactor n + lowerTailScaledMean n + (1 / 2 : ℝ) * log ε) +
      (ε * dx n - lowerTailScaledMean n) + log ((1 - q) / ε) +
      log (ε ^ (-(3 / 2 : ℝ)) * exp (-(ε * dx n)) * dy n) - log (2 * π) / 2 =
      I.sum (fun k => log (tZ n k)) + log (dy n) - π ^ 2 / (6 * ε) - (5 / 2 : ℝ) *
        log ε := by
    have h1 : upperTailLogFactor n = I.sum (fun k => log (partPartitionFn n k)) +
        I.sum (fun k => log (1 - q ^ k)) := by
      simp only [upperTailLogFactor, ← el, I, dp]
      exact d5 rfl fun k hk => log_mul (by linarith [(hzb k hk).1, (hzb k hk).2.2.2.1])
        (eK.mpr (ex (d3 (-ε)).le hq1 (by have := (d2.mp hk).1; omega))).ne'
    have h2 : (Icc 1 (n + 1)).sum (fun k => -log (1 - q ^ k)) =
        -log (1 - q) - I.sum (fun k => log (1 - q ^ k)) := by
      rw [show Icc 1 (n + 1) = insert 1 I by ext k; simp only [d2, gl, I, dp]; omega,
        sum_insert (by simp [I, dp]), gN, sum_neg_distrib]; ring
    have hlogJ : log (ε ^ (-(3 / 2 : ℝ)) * exp (-(ε * dx n)) * dy n) =
        -(3 / 2 : ℝ) * log ε - ε * dx n + log (dy n) := by
      rw [log_mul (by positivity) hJ0.ne', log_mul (by positivity) (by positivity),
        log_rpow hε, log_exp]; ring
    rw [eu, h1, h2, gZ hε.ne' (by positivity), gZ (by linarith) hε.ne', hlogJ]; ring
  simp only [Function.comp_apply]
  rw [hsid, exp_sub, exp_sub, eP, exp_sum, exp_log hJ0,
    fF rfl fun k hk => exp_log (by linarith [(hzb k hk).1] : 0 < tZ n k), ← hrepn]
  have hnp : 0 < (n : ℝ) := ec.mpr (by omega)
  have he52 : exp ((5 / 2 : ℝ) * log ε) =
      (π ^ (5 / 2 : ℝ) / (6 : ℝ) ^ (5 / 4 : ℝ)) / (n : ℝ) ^ (5 / 4 : ℝ) := by
    rw [e9, ← rpow_def_of_pos hε]; simp only [ε, saddleScale]
    rw [div_rpow f0.le (by positivity), fN, ← fC (by positivity),
      show (1 / 2 : ℝ) * (5 / 2 : ℝ) = 5 / 4 by norm_num, mul_rpow (by norm_num) hnp.le,
      div_mul_eq_div_div]
  have harg : (n : ℝ) * ε + π ^ 2 / (6 * ε) = π * sqrt (2 * (n : ℝ) / 3) := by
    rw [show π ^ 2 / (6 * ε) = (n : ℝ) * ε by dsimp only [ε]; rw [← c5 (by omega)]; field_simp,
      show (n : ℝ) * ε + (n : ℝ) * ε = π * (2 * (n : ℝ) / sqrt (6 * (n : ℝ))) by
        simp only [ε, saddleScale]; ring]
    congr 1; exact (div_eq_iff (by positivity)).mpr (by
      rw [← gQ (by positivity), show 2 * (n : ℝ) / 3 * (6 * (n : ℝ)) = (2 * (n : ℝ)) ^ 2 by ring,
        gY (by positivity)])
  rw [he52, e9 (exp (-(n : ℝ) * ε)), gA (reducedCoreCount n : ℝ),
    show exp (-(n : ℝ) * ε) / exp (π ^ 2 / (6 * ε)) = (exp (π * sqrt (2 * (n : ℝ) /
      3)))⁻¹ by
      rw [← exp_sub, ← gx, ← harg]; congr 1; ring]
  simp only [a403226Asymptotic]; have : π ^ (5 / 2 : ℝ) / (6 : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := by positivity
  have : (n : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := by positivity
  have : jovovicConstant ≠ 0 := by unfold jovovicConstant; positivity
  have : exp (π * sqrt (2 * (n : ℝ) / 3)) ≠ 0 := by positivity
  field_simp

/-- Resolution of Vladeta Jovovic's open conjecture for OEIS A403226:
the number `a(n)` of integer partitions of `2 * n` whose sum of distinct positive multiplicities
equals `n` satisfies
`a(n) ~ (sqrt(pi)*exp(3*(1 - gamma)/2) / (4 * 2^(1/4) * 3^(3/4))) * exp(pi*sqrt(2*n/3)) / n^(5/4)`
as `n -> infinity`, where `gamma` is the Euler-Mascheroni constant. -/
theorem oeis_a403226 :
    Filter.Tendsto (fun n : ℕ => (a403226 n : ℝ) / a403226Asymptotic n)
      Filter.atTop (nhds 1) := by
  have hdef_zero : Tendsto (fun n : ℕ => (collisionDefect n : ℝ) / a403226Asymptotic n)
      atTop (nhds 0) := by
    have hCpos : 0 < jovovicConstant := by simp only [jovovicConstant]; positivity
    set δc : ℝ := π * (sqrt (2 / 3) - 2 / 3); have hδc_pos : 0 < δc := by
      refine fr f0 (eK.mpr ?_)
      have h49 : (2 / 3 : ℝ) = sqrt (4 / 9) := by
        rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, gY (by norm_num)]
      calc (2 / 3 : ℝ) = sqrt (4 / 9) := h49
        _ < sqrt (2 / 3) := sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hdec : Tendsto (fun n : ℕ =>
        (16 / jovovicConstant) * (n : ℝ) ^ 4 * exp (-δc * sqrt (n : ℝ)))
        atTop (nhds 0) := by
      have hd := ((eF 8).comp (Tendsto.const_mul_atTop hδc_pos
          (tendsto_sqrt_atTop.comp en))).const_mul
        ((16 / jovovicConstant) / δc ^ 8)
      rw [eJ] at hd; refine hd.congr' ?_
      filter_upwards [d1 1] with n hn
      simp only [Function.comp_apply, f3,
        show sqrt (n : ℝ) ^ 8 = (sqrt (n : ℝ) ^ 2) ^ 4 by ring,
        fT (ef n), neg_mul]
      have : δc ^ 8 ≠ 0 := by positivity
      field_simp
    refine eb ?_ hdec
    filter_upwards [d1 1] with n hn
    have hnp : 0 < (n : ℝ) := ec.mpr hn; have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have haps : 0 < a403226Asymptotic n := by simp only [a403226Asymptotic]; positivity
    rw [ey (fh (ef _) haps.le)]; have hcb := ba n
    calc (collisionDefect n : ℝ) / a403226Asymptotic n
        ≤ (4 * ((n : ℝ) + 1) ^ 2 * exp (2 * π * sqrt (n : ℝ) / 3)) /
            a403226Asymptotic n := d0 hcb haps.le
      _ = (4 / jovovicConstant) * (((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (5 / 4 : ℝ)) *
            exp (-δc * sqrt (n : ℝ)) := by
          simp only [a403226Asymptotic, δc]
          rw [div_div_eq_mul_div, gX, mul_inv, ← gx,
            show 2 * (n : ℝ) / 3 = (2 / 3 : ℝ) * (n : ℝ) by ring,
            gQ (by norm_num : (0 : ℝ) ≤ 2 / 3)]
          have : exp (2 * π * sqrt (n : ℝ) / 3) * exp (-(π * (sqrt (2 / 3) * sqrt (n : ℝ)))) =
              exp (-(π * (sqrt (2 / 3) - 2 / 3)) * sqrt (n : ℝ)) := by
            rw [← eP]; congr 1; ring
          have hCne : jovovicConstant ≠ 0 := hCpos.ne'
          calc _ = (4 / jovovicConstant) * (((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (5 / 4 : ℝ)) *
                (exp (2 * π * sqrt (n : ℝ) / 3) *
                  exp (-(π * (sqrt (2 / 3) * sqrt (n : ℝ))))) := by
                field_simp
            _ = _ := by rw [this]
      _ ≤ (16 / jovovicConstant) * (n : ℝ) ^ 4 * exp (-δc * sqrt (n : ℝ)) := by
          have h1 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
            calc ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 :=
                  d4 (by positivity) (by linarith) 2
              _ = 4 * (n : ℝ) ^ 2 := by ring
          have h2 : (n : ℝ) ^ (5 / 4 : ℝ) ≤ (n : ℝ) ^ 2 := by
            rw [← eW]; exact rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          have h3 : ((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ (5 / 4 : ℝ) ≤ 4 * (n : ℝ) ^ 4 := by
            calc _ ≤ (4 * (n : ℝ) ^ 2) * (n : ℝ) ^ 2 :=
                  em h1 h2 (by positivity) (by positivity)
              _ = 4 * (n : ℝ) ^ 4 := by ring
          have hm := dX (dW h3 (show 0 ≤ 4 / jovovicConstant by positivity))
            (d3 (-δc * sqrt (n : ℝ))).le
          exact hm.trans (gh (by ring))
  simpa using (reducedCoreCount_asymptotic.sub hdef_zero).congr fun n => by
    have h := aO n
    have hr : (a403226 n : ℝ) = (reducedCoreCount n : ℝ) - (collisionDefect n : ℝ) := by
      have : (a403226 n : ℝ) + (collisionDefect n : ℝ) = (reducedCoreCount n : ℝ) := by
        exact_mod_cast h
      linarith
    rw [← sub_div, hr]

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
  have hpart1 : ∀ n : ℕ, 0 ≤ ((c - 1 : ℕ) : ℤ) * (n : ℤ) + b → 0 ≤ (c : ℤ) * (n : ℤ) + b →
      linearMultPartitionCount c b n + forwardCollisionDefect c b n =
        reducedCoreCount (((c - 1 : ℕ) : ℤ) * (n : ℤ) + b).toNat +
          reverseCollisionDefect c b n := by
    intro n hN hM; set M := ((c : ℤ) * (n : ℤ) + b).toNat
    set N := (((c - 1 : ℕ) : ℤ) * (n : ℤ) + b).toNat; have hMN : M = N + n := by
      have hzM : (M : ℤ) = (c : ℤ) * (n : ℤ) + b := Int.toNat_of_nonneg hM
      have hzN : (N : ℤ) = ((c - 1 : ℕ) : ℤ) * (n : ℤ) + b := Int.toNat_of_nonneg hN
      have hc1 : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
      have : (M : ℤ) = (N : ℤ) + (n : ℤ) := by rw [hzM, hzN, hc1, sub_mul, eY]; ring
      exact_mod_cast this
    have hgen := aN M n (by omega)
    rw [show M - n = N by omega] at hgen
    simp only [linearMultPartitionCount, if_neg (show ¬((c : ℤ) * (n : ℤ) + b < 0) by omega),
      forwardCollisionDefect, reverseCollisionDefect]
    exact hgen
  have hpart2 : Tendsto
      (fun n : ℕ => (linearMultPartitionCount c b n : ℝ) / linearMultAsymptotic c n)
      atTop (nhds 1) := by
    set Nf : ℕ → ℕ := fun n => (((c - 1 : ℕ) : ℤ) * (n : ℤ) + b).toNat
    have hc1_pos : 1 ≤ c - 1 := by omega
    have hc1_r : 0 < ((c - 1 : ℕ) : ℝ) := ec.mpr hc1_pos
    have hNf_atTop : Tendsto Nf atTop atTop := by
      rw [Filter.tendsto_atTop]; intro K
      filter_upwards [d1 (K + b.natAbs + 1)] with n hn
      have h1 : (n : ℤ) ≤ ((c - 1 : ℕ) : ℤ) * (n : ℤ) := fa (by omega) (by omega)
      simp only [Nf]; omega
    have hcore_comp := reducedCoreCount_asymptotic.comp hNf_atTop
    have hasymp_ratio : Tendsto (fun n : ℕ => a403226Asymptotic (Nf n) / linearMultAsymptotic c n)
        atTop (nhds 1) := by
      have hpow_rat : Tendsto
          (fun n : ℕ => (((c - 1 : ℕ) : ℝ) * (n : ℝ) / (Nf n : ℝ)) ^ (5 / 4 : ℝ))
          atTop (nhds 1) := by
        have hbase : Tendsto (fun n : ℕ => (1 : ℝ) + (b : ℝ) / (((c - 1 : ℕ) : ℝ) * (n : ℝ)))
            atTop (nhds 1) := by
          simpa using fo.add (fo.div_atTop (Tendsto.const_mul_atTop hc1_r en))
        have hinv := hbase.inv₀ one_ne_zero; rw [inv_one] at hinv
        have hrp := ((continuousAt_rpow_const 1 (5 / 4) (Or.inl one_ne_zero)).tendsto).comp hinv
        simp only [one_rpow] at hrp; refine hrp.congr' ?_
        filter_upwards [d1 (b.natAbs + 1)] with n hn
        have hN_nn : 0 ≤ ((c - 1 : ℕ) : ℤ) * (n : ℤ) + b := by
          have : (n : ℤ) ≤ ((c - 1 : ℕ) : ℤ) * (n : ℤ) := fa (by omega) (by omega)
          omega
        have hN_c : (Nf n : ℝ) = ((c - 1 : ℕ) : ℝ) * (n : ℝ) + (b : ℝ) := by
          have hz : (Nf n : ℤ) = ((c - 1 : ℕ) : ℤ) * (n : ℤ) + b := Int.toNat_of_nonneg hN_nn
          exact_mod_cast hz
        simp only [Function.comp_apply, hN_c]; congr 1
        have : ((c - 1 : ℕ) : ℝ) ≠ 0 := hc1_r.ne'
        have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      have hexp_rat : Tendsto (fun n : ℕ => exp (π * (sqrt (2 * (Nf n : ℝ) / 3) -
            sqrt (2 * ((c - 1 : ℕ) : ℝ) * (n : ℝ) / 3))))
          atTop (nhds 1) := by
        have hdiff : Tendsto (fun n : ℕ => sqrt (2 * (Nf n : ℝ) / 3) -
              sqrt (2 * ((c - 1 : ℕ) : ℝ) * (n : ℝ) / 3))
            atTop (nhds 0) := by
          refine eb ?_ (show Tendsto (fun n : ℕ =>
                (2 * |(b : ℝ)| / 3) / sqrt (2 * ((c - 1 : ℕ) : ℝ) * (n : ℝ) / 3))
              atTop (nhds 0) from fo.div_atTop (tendsto_sqrt_atTop.comp
                  (((Tendsto.const_mul_atTop (by positivity : 0 < 2 * ((c - 1 : ℕ) : ℝ))
                    en).atTop_mul_const
                      (by norm_num : (0 : ℝ) < 1 / 3)).congr fun n => by
                        ring)))
          filter_upwards [d1 (b.natAbs + 1)] with n hn
          have hN_nn : 0 ≤ ((c - 1 : ℕ) : ℤ) * (n : ℤ) + b := by
            have : (n : ℤ) ≤ ((c - 1 : ℕ) : ℤ) * (n : ℤ) := fa (by omega) (by omega)
            omega
          have hN_c : (Nf n : ℝ) = ((c - 1 : ℕ) : ℝ) * (n : ℝ) + (b : ℝ) := by
            have hz : (Nf n : ℤ) = ((c - 1 : ℕ) : ℤ) * (n : ℤ) + b := Int.toNat_of_nonneg hN_nn
            exact_mod_cast hz
          set s1 := sqrt (2 * (Nf n : ℝ) / 3); set s2 := sqrt (2 * ((c - 1 : ℕ) : ℝ) * (n : ℝ) / 3)
          have hs2p : 0 < s2 := fy.mpr (by have : 0 < (n : ℝ) := ec.mpr (by omega); positivity)
          have hconj : s1 - s2 = (2 * (b : ℝ) / 3) / (s1 + s2) := by
            rw [eq_div_iff (by linarith [gM (2 * (Nf n : ℝ) / 3)])]
            have : (s1 - s2) * (s1 + s2) = s1 ^ 2 - s2 ^ 2 := by ring
            rw [this, fT (by positivity), fT (by positivity), hN_c]; ring
          have hs1nn : 0 ≤ s1 := gM _
          rw [hconj, fl, abs_div, eR (add_pos_of_nonneg_of_pos hs1nn hs2p), abs_div,
            fs, eR eV, eR (by norm_num : (0 : ℝ) < 3)]
          exact fQ (by positivity) hs2p (by linarith)
        simpa only [Function.comp_def, fm] using
          (continuous_exp.tendsto 0).comp (by simpa only [eJ] using hdiff.const_mul π)
      simpa using (hpow_rat.mul hexp_rat).congr' (by
        filter_upwards [d1 (b.natAbs + 1), hNf_atTop.eventually_ge_atTop 1] with n hn hN1
        have hnp : 0 < (n : ℝ) := ec.mpr (by omega)
        have hNp : 0 < (Nf n : ℝ) := ec.mpr hN1
        have hCne : jovovicConstant ≠ 0 := (by simp only [jovovicConstant]; positivity :
          0 < jovovicConstant).ne'
        simp only [a403226Asymptotic, linearMultAsymptotic]
        rw [div_rpow (by positivity) hNp.le, mul_rpow hc1_r.le hnp.le, go, exp_sub]
        have : ((c - 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := by positivity
        have : (n : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := by positivity
        have : (Nf n : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := by positivity
        have : exp (π * sqrt (2 * ((c - 1 : ℕ) : ℝ) * (n : ℝ) / 3)) ≠ 0 := (d3 _).ne'
        field_simp)
    have hmain : Tendsto (fun n : ℕ => (reducedCoreCount (Nf n) : ℝ) / linearMultAsymptotic c n)
        atTop (nhds 1) := by
      simpa using (hcore_comp.mul hasymp_ratio).congr' (by
        filter_upwards [hNf_atTop.eventually_ge_atTop 1] with n hN1
        have haps : a403226Asymptotic (Nf n) ≠ 0 := ne_of_gt (by
          simp only [a403226Asymptotic]; have : 0 < (Nf n : ℝ) := ec.mpr hN1
          have : 0 < jovovicConstant := by simp only [jovovicConstant]; positivity
          positivity)
        simp only [Function.comp_apply]; field_simp)
    have hdef : Tendsto (fun n : ℕ =>
        ((linearMultPartitionCount c b n : ℝ) - (reducedCoreCount (Nf n) : ℝ)) /
          linearMultAsymptotic c n) atTop (nhds 0) := by
      set δc : ℝ := π * (sqrt (2 * ((c - 1 : ℕ) : ℝ) / 3) - sqrt (2 * ((c : ℝ) - 7 / 6) / 3))
      have hδc_pos : 0 < δc := by
        have hc1_c : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
          rw [f8 (by omega : 1 ≤ c), fB]
        have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        exact fr f0 (eK.mpr (sqrt_lt_sqrt (by linarith) (by rw [hc1_c]; linarith)))
      have hCpos : 0 < jovovicConstant := by simp only [jovovicConstant]; positivity
      set Kconst : ℝ := ((c - 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) / jovovicConstant *
        ((2 : ℝ) ^ (3 * c) * ((c : ℝ) + 1) ^ 2 + 2)
      have hdec : Tendsto (fun n : ℕ => Kconst * (n : ℝ) ^ 4 * exp (-δc * sqrt (n : ℝ)))
          atTop (nhds 0) := by
        have hd := ((eF 8).comp (Tendsto.const_mul_atTop hδc_pos
            (tendsto_sqrt_atTop.comp en))).const_mul
          (Kconst / δc ^ 8)
        rw [eJ] at hd; refine hd.congr' ?_
        filter_upwards [d1 1] with n _
        simp only [Function.comp_apply, f3,
          show sqrt (n : ℝ) ^ 8 = (sqrt (n : ℝ) ^ 2) ^ 4 by ring,
          fT (ef n), neg_mul]
        have : δc ^ 8 ≠ 0 := by positivity
        field_simp
      refine eb ?_ hdec
      filter_upwards [d1 (6 * b.natAbs + 1)] with n hn
      have hnp : 0 < (n : ℝ) := ec.mpr (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hN_nn : 0 ≤ ((c - 1 : ℕ) : ℤ) * (n : ℤ) + b := by
        have : (n : ℤ) ≤ ((c - 1 : ℕ) : ℤ) * (n : ℤ) := fa (by omega) (by omega); omega
      have hM_nn : 0 ≤ (c : ℤ) * (n : ℤ) + b := by
        have : (2 : ℤ) * (n : ℤ) ≤ (c : ℤ) * (n : ℤ) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega); omega
      have hid := hpart1 n hN_nn hM_nn
      have habs_d : |(linearMultPartitionCount c b n : ℝ) - (reducedCoreCount (Nf n) : ℝ)| ≤
          (forwardCollisionDefect c b n : ℝ) + (reverseCollisionDefect c b n : ℝ) := by
        have hr : (linearMultPartitionCount c b n : ℝ) + (forwardCollisionDefect c b n : ℝ) =
            (reducedCoreCount (Nf n) : ℝ) + (reverseCollisionDefect c b n : ℝ) := by
          exact_mod_cast hid
        have hf0 : 0 ≤ (forwardCollisionDefect c b n : ℝ) := ef _
        have hr0 : 0 ≤ (reverseCollisionDefect c b n : ℝ) := ef _; rw [gj]; constructor <;> linarith
      have hsd := bb c hc b n (by omega)
      have hX_le : ((c : ℝ) - 4 / 3) * (n : ℝ) + (b : ℝ) ≤ ((c : ℝ) - 7 / 6) * (n : ℝ) := by
        have hb6 : 6 * |(b : ℝ)| ≤ (n : ℝ) := by
          rw [show |(b : ℝ)| = (b.natAbs : ℝ) by simp]; exact_mod_cast (by omega : 6 * b.natAbs ≤ n)
        linarith [le_abs_self (b : ℝ)]
      have hpoly_le : ((2 : ℝ) ^ (3 * c) * ((((c - 1 : ℕ) : ℝ) * (n : ℝ) + (b : ℝ)) + 1) ^ 2 + 2) *
          (n : ℝ) ^ (5 / 4 : ℝ) ≤
          ((2 : ℝ) ^ (3 * c) * ((c : ℝ) + 1) ^ 2 + 2) * (n : ℝ) ^ 4 := by
        have hlin : (((c - 1 : ℕ) : ℝ) * (n : ℝ) + (b : ℝ)) + 1 ≤ ((c : ℝ) + 1) * (n : ℝ) := by
          have hc1_c : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
            rw [f8 (by omega : 1 ≤ c), fB]
          have hb_n : (b : ℝ) ≤ (n : ℝ) := dY (le_abs_self _)
            (by
              rw [show |(b : ℝ)| = (b.natAbs : ℝ) by simp]
              exact_mod_cast (by omega : b.natAbs ≤ n))
          rw [hc1_c]; linarith
        have hlin_nn : 0 ≤ (((c - 1 : ℕ) : ℝ) * (n : ℝ) + (b : ℝ)) + 1 := by
          have hz : (Nf n : ℤ) = ((c - 1 : ℕ) : ℤ) * (n : ℤ) + b := Int.toNat_of_nonneg hN_nn
          have hc' : (Nf n : ℝ) = ((c - 1 : ℕ) : ℝ) * (n : ℝ) + (b : ℝ) := by exact_mod_cast hz
          rw [← hc']; positivity
        have hsq : ((((c - 1 : ℕ) : ℝ) * (n : ℝ) + (b : ℝ)) + 1) ^ 2 ≤
            ((c : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 := by
          calc _ ≤ (((c : ℝ) + 1) * (n : ℝ)) ^ 2 := d4 hlin_nn hlin 2
            _ = _ := by ring
        have hn54 : (n : ℝ) ^ (5 / 4 : ℝ) ≤ (n : ℝ) ^ 2 := by
          rw [← eW]; exact rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        have h1_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
        have hbra : (2 : ℝ) ^ (3 * c) * ((((c - 1 : ℕ) : ℝ) * (n : ℝ) + (b : ℝ)) + 1) ^ 2 + 2 ≤
            ((2 : ℝ) ^ (3 * c) * ((c : ℝ) + 1) ^ 2 + 2) * (n : ℝ) ^ 2 := by
          have := dW hsq (by positivity : 0 ≤ (2 : ℝ) ^ (3 * c))
          linarith
        calc _ ≤ (((2 : ℝ) ^ (3 * c) * ((c : ℝ) + 1) ^ 2 + 2) * (n : ℝ) ^ 2) * (n : ℝ) ^ 2 :=
              em hbra hn54 (by positivity) (by positivity)
          _ = _ := by ring
      have hlma_pos : 0 < linearMultAsymptotic c n := by
        simp only [linearMultAsymptotic]; positivity
      rw [fl, abs_div, eR hlma_pos]
      calc _ ≤ ((forwardCollisionDefect c b n : ℝ) + (reverseCollisionDefect c b n : ℝ)) /
              linearMultAsymptotic c n := d0 habs_d hlma_pos.le
        _ ≤ (((2 : ℝ) ^ (3 * c) * ((((c - 1 : ℕ) : ℝ) * (n : ℝ) + (b : ℝ)) + 1) ^ 2 + 2) *
              exp (π * sqrt (2 * ((c : ℝ) - 7 / 6) / 3 * (n : ℝ)))) /
              linearMultAsymptotic c n :=
            d0 (dY hsd (dW (ei.mpr (dW (fZ (by linarith)) f0.le)) (by positivity))) hlma_pos.le
        _ = (((c - 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) / jovovicConstant) *
              (((2 : ℝ) ^ (3 * c) * ((((c - 1 : ℕ) : ℝ) * (n : ℝ) + (b : ℝ)) + 1) ^ 2 + 2) *
                (n : ℝ) ^ (5 / 4 : ℝ)) *
              exp (-δc * sqrt (n : ℝ)) := by
            simp only [linearMultAsymptotic, δc]
            have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
            rw [gQ (by linarith : 0 ≤ 2 * ((c : ℝ) - 7 / 6) / 3),
              show 2 * ((c - 1 : ℕ) : ℝ) * (n : ℝ) / 3 =
                (2 * ((c - 1 : ℕ) : ℝ) / 3) * (n : ℝ) by ring,
              gQ (by positivity)]
            have hex : exp (π * (sqrt (2 * ((c : ℝ) - 7 / 6) / 3) * sqrt (n : ℝ))) /
                exp (π * (sqrt (2 * ((c - 1 : ℕ) : ℝ) / 3) * sqrt (n : ℝ))) =
                exp (-(π * (sqrt (2 * ((c - 1 : ℕ) : ℝ) / 3) -
                  sqrt (2 * ((c : ℝ) - 7 / 6) / 3))) * sqrt (n : ℝ)) := by
              rw [← exp_sub]; congr 1; ring
            have : jovovicConstant ≠ 0 := hCpos.ne'
            have : ((c - 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := by positivity
            have : (n : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := by positivity
            have : exp (π * (sqrt (2 * ((c - 1 : ℕ) : ℝ) / 3) * sqrt (n : ℝ))) ≠ 0 := (d3 _).ne'
            rw [← hex]; field_simp
        _ ≤ Kconst * (n : ℝ) ^ 4 * exp (-δc * sqrt (n : ℝ)) := by
            simp only [Kconst]
            have hm := dX (dW hpoly_le
                (show 0 ≤ ((c - 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) / jovovicConstant by positivity))
              (d3 (-δc * sqrt (n : ℝ))).le
            exact hm.trans (gh (by ring))
    simpa using (hmain.add hdef).congr fun n => by rw [← add_div, add_sub_cancel]
  refine ⟨hpart1, hpart2, ?_⟩
  have hhr := hardy_ramanujan_partition_asymptotic.2.comp
    (show Tendsto (fun n : ℕ => (c - 1) * n) atTop atTop from
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by omega)) Filter.tendsto_id)
  have hquot := (hpart2.div hhr one_ne_zero).mul_const
    (sqrt π * exp (3 * (1 - eulerMascheroniConstant) / 2))
  simp only [div_one, eY] at hquot; refine hquot.congr' ?_
  filter_upwards [d1 1] with n hn
  have hnp : 0 < (n : ℝ) := ec.mpr hn; have hc1p : 0 < ((c - 1 : ℕ) : ℝ) := ec.mpr (by omega)
  simp only [linearMultAsymptotic, hardyRamanujanAsymptotic, jovovicConstant]
  have hcm : (((c - 1) * n : ℕ) : ℝ) = ((c - 1 : ℕ) : ℝ) * (n : ℝ) := gP _ _
  change (linearMultPartitionCount c b n : ℝ) / _ /
    ((partitionCount ((c - 1) * n) : ℝ) / (_ / (4 * (((c - 1) * n : ℕ) : ℝ) * sqrt 3))) * _ = _
  rw [hcm]; have hrad : 4 * sqrt 3 * (6 : ℝ) ^ (1 / 4 : ℝ) =
      4 * (2 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_rpow eV.le (by norm_num), fN]
    calc 4 * (3 : ℝ) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ))
        = 4 * (2 : ℝ) ^ (1 / 4 : ℝ) * ((3 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = 4 * (2 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← eZ (by norm_num)]; norm_num
  have hcn_pow : ((c - 1 : ℕ) : ℝ) * (n : ℝ) * (6 * ((c - 1 : ℕ) : ℝ) * (n : ℝ)) ^ (1 / 4 : ℝ) =
      (6 : ℝ) ^ (1 / 4 : ℝ) * ((c - 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) := by
    rw [mul_rpow (by positivity) hnp.le, mul_rpow (by norm_num) hc1p.le]
    have h1 : ((c - 1 : ℕ) : ℝ) * ((c - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) =
        ((c - 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
      conv_lhs => rw [show ((c - 1 : ℕ) : ℝ) = ((c - 1 : ℕ) : ℝ) ^ (1 : ℝ) by rw [rpow_one]]
      rw [show (((c - 1 : ℕ) : ℝ) ^ (1 : ℝ)) ^ (1 / 4 : ℝ) =
        ((c - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) by rw [← fC hc1p.le]; norm_num,
        ← eZ hc1p]; norm_num
    have h2 : (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
      conv_lhs => rw [show (n : ℝ) = (n : ℝ) ^ (1 : ℝ) by rw [rpow_one]]
      rw [show ((n : ℝ) ^ (1 : ℝ)) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) by
        rw [← fC hnp.le]; norm_num, ← eZ hnp]; norm_num
    rw [← h1, ← h2]; ring
  rw [show 2 * (((c - 1 : ℕ) : ℝ) * (n : ℝ)) / 3 = 2 * ((c - 1 : ℕ) : ℝ) * (n : ℝ) / 3 by ring]
  set E := exp (π * sqrt (2 * ((c - 1 : ℕ) : ℝ) * (n : ℝ) / 3))
  set G := sqrt π * exp (3 * (1 - eulerMascheroniConstant) / 2)
  set D := 4 * (2 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ); have hE : E ≠ 0 := (d3 _).ne'
  have hG : G ≠ 0 := by simp only [G]; positivity
  have hD : D ≠ 0 := by simp only [D]; positivity
  have hc54 : ((c - 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := by positivity
  have hn54 : (n : ℝ) ^ (5 / 4 : ℝ) ≠ 0 := by positivity
  have hs3 : sqrt 3 ≠ 0 := (fy.mpr (by norm_num)).ne'
  by_cases hp0 : (partitionCount ((c - 1) * n) : ℝ) = 0
  · simp [hp0]
  · field_simp
    have hkey : 4 * ((c - 1 : ℕ) : ℝ) * (n : ℝ) * sqrt 3 *
        (6 * ((c - 1 : ℕ) : ℝ) * (n : ℝ)) ^ (1 / 4 : ℝ) =
        D * ((c - 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) := by
      calc 4 * ((c - 1 : ℕ) : ℝ) * (n : ℝ) * sqrt 3 *
            (6 * ((c - 1 : ℕ) : ℝ) * (n : ℝ)) ^ (1 / 4 : ℝ)
          = 4 * sqrt 3 * (((c - 1 : ℕ) : ℝ) * (n : ℝ) *
              (6 * ((c - 1 : ℕ) : ℝ) * (n : ℝ)) ^ (1 / 4 : ℝ)) := by ring
        _ = (4 * sqrt 3 * (6 : ℝ) ^ (1 / 4 : ℝ)) *
              ((c - 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) := by rw [hcn_pow]; ring
        _ = D * ((c - 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) := by rw [hrad]
    rw [show ((c - 1 : ℕ) : ℝ) * (n : ℝ) * 6 = 6 * ((c - 1 : ℕ) : ℝ) * (n : ℝ) by ring]
    linear_combination -(linearMultPartitionCount c b n : ℝ) * hkey
end

end OeisA403226

end
