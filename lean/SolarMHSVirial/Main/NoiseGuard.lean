-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs
public import SolarMHSVirial.Proofs.GaussianGuard
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

public section

/-!
# Theorem 4 (2), (3): the threshold for all directions and the held-out half
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

namespace NoiseGuard

open scoped MatrixOrder

theorem noiseCov_submatrix {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : β → α)
    (JH : Matrix α (ι × Fin 2) ℝ) (Jz : Matrix α ι ℝ) (σH : ι × Fin 2 → ℝ) (σz : ι → ℝ) :
    noiseCov (JH.submatrix e id) (Jz.submatrix e id) σH σz = (noiseCov JH Jz σH σz).submatrix e e := by
  ext i j
  simp [noiseCov, Matrix.mul_apply]

theorem rank_submatrix_le_card {α β : Type*} [Fintype α] [Fintype β] (e : β → α) (A : Matrix α α ℝ) :
    (A.submatrix e e).rank ≤ Fintype.card α :=
  (rank_submatrix_le A e e).trans A.rank_le_card_width

/-- Every function is continuous on the finite spectrum of a matrix. -/
theorem continuousOn_spectrum (Cov : Matrix κ κ ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ Cov) :=
  Cov.finite_real_spectrum.continuousOn f

/-- The square root `Σ^{1/2}`. -/
@[expose] noncomputable def root (Cov : Matrix κ κ ℝ) : Matrix κ κ ℝ := cfc Real.sqrt Cov

omit [Fintype κ] [DecidableEq κ] in
theorem isSelfAdjoint_of {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) : IsSelfAdjoint Cov := hC.isHermitian

theorem root_mul_root {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) : root Cov * root Cov = Cov := by
  have hs := isSelfAdjoint_of hC
  rw [root, ← cfc_mul _ _ Cov (continuousOn_spectrum _ _) (continuousOn_spectrum _ _)]
  conv_rhs => rw [← cfc_id ℝ Cov hs]
  exact cfc_congr fun x hx => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hC.nonneg hx)

theorem mul_pinvSqrt {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) : Cov * pinvSqrt Cov = root Cov := by
  have hs := isSelfAdjoint_of hC
  conv_lhs => enter [1]; rw [← cfc_id ℝ Cov hs]
  rw [root, pinvSqrt, ← cfc_mul _ _ Cov (continuousOn_spectrum _ _) (continuousOn_spectrum _ _)]
  exact cfc_congr fun x _ => by simpa [div_eq_mul_inv] using Real.div_sqrt (x := x)

theorem pinvSqrt_comm_root (Cov : Matrix κ κ ℝ) : pinvSqrt Cov * root Cov = root Cov * pinvSqrt Cov :=
  cfc_commute_cfc _ _ Cov

theorem pinvSqrt_comm {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) : pinvSqrt Cov * Cov = Cov * pinvSqrt Cov := by
  have h := (cfc_commute_cfc (fun x : ℝ => (√x)⁻¹) id Cov).eq
  rwa [cfc_id ℝ Cov (isSelfAdjoint_of hC)] at h

/-- The projection `Σ^{1/2} Σ^{+/2}` on the range of `Σ`. -/
@[expose] noncomputable def proj (Cov : Matrix κ κ ℝ) : Matrix κ κ ℝ := root Cov * pinvSqrt Cov

theorem proj_mul_root {Cov : Matrix κ κ ℝ} : proj Cov * root Cov = root Cov := by
  rw [proj, root, pinvSqrt, ← cfc_mul _ _ Cov (continuousOn_spectrum _ _) (continuousOn_spectrum _ _),
    ← cfc_mul _ _ Cov (continuousOn_spectrum _ _) (continuousOn_spectrum _ _)]
  refine cfc_congr fun x _ => ?_
  by_cases h : √x = 0
  · simp [h]
  · simp [h]

theorem proj_mul_proj {Cov : Matrix κ κ ℝ} : proj Cov * proj Cov = proj Cov := by
  conv_lhs => enter [2]; rw [proj]
  rw [← Matrix.mul_assoc, proj_mul_root, proj]

theorem proj_mul_self {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) : proj Cov * Cov = Cov := by
  conv_lhs => enter [2]; rw [← root_mul_root hC]
  rw [← Matrix.mul_assoc, proj_mul_root, root_mul_root hC]

theorem mul_pinvSqrt_mul {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) : Cov * pinvSqrt Cov * pinvSqrt Cov = proj Cov := by
  rw [mul_pinvSqrt hC, proj]

theorem root_transpose (Cov : Matrix κ κ ℝ) : (root Cov)ᵀ = root Cov := by
  have h : star (root Cov) = root Cov := cfc_predicate (p := IsSelfAdjoint) Real.sqrt Cov
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

theorem pinvSqrt_transpose (Cov : Matrix κ κ ℝ) : (pinvSqrt Cov)ᵀ = pinvSqrt Cov := by
  have h : star (pinvSqrt Cov) = pinvSqrt Cov := cfc_predicate (p := IsSelfAdjoint) (fun x : ℝ => (√x)⁻¹) Cov
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

theorem proj_transpose (Cov : Matrix κ κ ℝ) : (proj Cov)ᵀ = proj Cov := by
  rw [proj, Matrix.transpose_mul, root_transpose, pinvSqrt_transpose, pinvSqrt_comm_root]

theorem rank_proj {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) : (proj Cov).rank = Cov.rank := by
  apply le_antisymm
  · rw [← mul_pinvSqrt_mul hC, Matrix.mul_assoc]
    exact rank_mul_le_left _ _
  · conv_lhs => rw [← proj_mul_self hC]
    exact rank_mul_le_left _ _

theorem root_eq_sqrt {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) : CFC.sqrt Cov = root Cov := by
  rw [CFC.sqrt_eq_real_sqrt Cov hC.nonneg, root, cfcₙ_eq_cfc]

omit [DecidableEq κ] in
/-- For a symmetric matrix `S`: `c · S² b = (S c) · (S b)`. -/
theorem dot_sq {S : Matrix κ κ ℝ} (hS : Sᵀ = S) (c b : κ → ℝ) : c ⬝ᵥ ((S * S) *ᵥ b) = (S *ᵥ c) ⬝ᵥ (S *ᵥ b) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS]

omit [DecidableEq κ] in
theorem abs_dot_le (c b : κ → ℝ) : |c ⬝ᵥ b| ≤ √(c ⬝ᵥ c) * √(b ⬝ᵥ b) := by
  rw [← Real.sqrt_mul (by simpa using dotProduct_self_star_nonneg c), ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c b
  simpa [dotProduct, sq] using this

/-- The quotient of the statistic is at most the length of the whitened vector. -/
theorem quotient_le {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) (c c₀ : κ → ℝ) :
    |c ⬝ᵥ (Cov *ᵥ c₀)| / √(c ⬝ᵥ (Cov *ᵥ c)) ≤
      √((pinvSqrt Cov *ᵥ (Cov *ᵥ c₀)) ⬝ᵥ (pinvSqrt Cov *ᵥ (Cov *ᵥ c₀))) := by
  have hr := root_mul_root hC
  have ht := root_transpose Cov
  have h1 : c ⬝ᵥ (Cov *ᵥ c₀) = (root Cov *ᵥ c) ⬝ᵥ (root Cov *ᵥ c₀) := by rw [← dot_sq ht, hr]
  have h2 : c ⬝ᵥ (Cov *ᵥ c) = (root Cov *ᵥ c) ⬝ᵥ (root Cov *ᵥ c) := by rw [← dot_sq ht, hr]
  rw [Matrix.mulVec_mulVec, pinvSqrt_comm hC, mul_pinvSqrt hC, h1, h2]
  apply div_le_of_le_mul₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [mul_comm]
  exact abs_dot_le _ _

theorem dot_pos {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) {c : κ → ℝ} (hc : Cov *ᵥ c ≠ 0) : 0 < c ⬝ᵥ (Cov *ᵥ c) := by
  refine lt_of_le_of_ne (by simpa using hC.dotProduct_mulVec_nonneg c) fun h => hc ?_
  rw [← root_mul_root hC, dot_sq (root_transpose Cov)] at h
  have h0 := dotProduct_self_eq_zero.mp h.symm
  rw [← root_mul_root hC, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

theorem le_zRaw {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) {g : κ → ℝ} (hg : ∃ c, g = Cov *ᵥ c) {c : κ → ℝ}
    (hc : Cov *ᵥ c ≠ 0) : |c ⬝ᵥ g| / √(c ⬝ᵥ (Cov *ᵥ c)) ≤ zRaw Cov g := by
  obtain ⟨c₀, rfl⟩ := hg
  refine le_csSup ⟨√((pinvSqrt Cov *ᵥ (Cov *ᵥ c₀)) ⬝ᵥ (pinvSqrt Cov *ᵥ (Cov *ᵥ c₀))), ?_⟩ ⟨c, hc, rfl⟩
  rintro x ⟨b, _, rfl⟩
  exact quotient_le hC b c₀

end NoiseGuard

/-- **Theorem 4 (2)**, the rank. If the test fields are products of `N_xy` horizontal fields and of at least one vertical
function with the value `1` on the photosphere, their values on the pixels do not depend on the vertical function, and the rank of `Σ_g` is at
most `N_xy`, and at most the number `K` of test fields. -/
theorem noiseCov_rank {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty β] (dA : ℝ)
    (w : α → ι → Fin 2 → ℝ) (f : β → ℝ) (hf : ∀ m, f m = 1) (G : Fin 2 → Matrix ι ι ℝ) (BH : ι → Fin 2 → ℝ) (Bz : ι → ℝ)
    (σH : ι × Fin 2 → ℝ) (σz : ι → ℝ) :
    let W : α × β → ι → Fin 2 → ℝ := fun k j c => f k.2 * w k.1 j c
    (noiseCov (noiseJH dA W Bz) (noiseJz dA W G BH Bz) σH σz).rank ≤ Fintype.card α ∧
      Fintype.card α ≤ Fintype.card (α × β) := by
  intro W
  have hW : W = fun k => w k.1 := by funext k j c; simp [W, hf]
  have h1 : noiseJH dA W Bz = (noiseJH dA w Bz).submatrix Prod.fst id := by rw [hW]; rfl
  have h2 : noiseJz dA W G BH Bz = (noiseJz dA w G BH Bz).submatrix Prod.fst id := by rw [hW]; rfl
  refine ⟨?_, ?_⟩
  · rw [h1, h2, NoiseGuard.noiseCov_submatrix]
    exact NoiseGuard.rank_submatrix_le_card _ _
  · rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos

/-- **Theorem 4 (2)**, the whitened statistic: for `Σ ≠ 0` and `ĝ` in the range of `Σ`, `Z_raw` is the length of `Σ^{+/2} ĝ`. -/
theorem zRaw_eq {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) (h0 : Cov ≠ 0) {g : κ → ℝ} (hg : ∃ c, g = Cov *ᵥ c) :
    zRaw Cov g = √((pinvSqrt Cov *ᵥ g) ⬝ᵥ (pinvSqrt Cov *ᵥ g)) := by
  have hg' := hg
  obtain ⟨c₀, rfl⟩ := hg
  apply le_antisymm
  · refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
    rintro x ⟨b, _, rfl⟩
    exact NoiseGuard.quotient_le hC b c₀
  · by_cases h : Cov *ᵥ c₀ = 0
    · obtain ⟨b, hb⟩ : ∃ b, Cov *ᵥ b ≠ 0 := by
        by_contra! hn
        exact h0 (Matrix.ext_iff_mulVec.mpr fun v => by rw [hn, Matrix.zero_mulVec])
      rw [h, Matrix.mulVec_zero, dotProduct_zero, Real.sqrt_zero]
      exact (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)).trans
        (NoiseGuard.le_zRaw hC ⟨0, (Matrix.mulVec_zero Cov).symm⟩ hb)
    · refine le_trans (le_of_eq ?_) (NoiseGuard.le_zRaw hC hg' h)
      have hp := NoiseGuard.dot_pos hC h
      rw [abs_of_pos hp, Real.div_sqrt, Matrix.mulVec_mulVec, NoiseGuard.pinvSqrt_comm hC, NoiseGuard.mul_pinvSqrt hC,
        ← NoiseGuard.dot_sq (NoiseGuard.root_transpose Cov), NoiseGuard.root_mul_root hC]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace NoiseGuard

section projection

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

/-- The orthogonal projection of a standard Gaussian vector on a subspace is a standard Gaussian vector of the subspace. -/
theorem map_orthogonalProjection (U : Submodule ℝ F) :
    (ProbabilityTheory.stdGaussian F).map U.orthogonalProjectionOnto = ProbabilityTheory.stdGaussian U := by
  have : IsProbabilityMeasure ((ProbabilityTheory.stdGaussian F).map U.orthogonalProjectionOnto) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  apply Measure.ext_of_charFunDual
  ext L
  have hn : ‖L.comp U.orthogonalProjectionOnto‖ = ‖L‖ := by
    apply le_antisymm
    · refine (L.opNorm_comp_le _).trans ?_
      exact mul_le_of_le_one_right (norm_nonneg _) U.orthogonalProjectionOnto_norm_le
    · refine L.opNorm_le_bound (norm_nonneg _) fun u => ?_
      have h := (L.comp U.orthogonalProjectionOnto).le_opNorm (u : F)
      simpa using h
  rw [charFunDual_map, ProbabilityTheory.charFunDual_stdGaussian, ProbabilityTheory.charFunDual_stdGaussian, hn]

/-- The length of the orthogonal projection of a standard Gaussian vector on a subspace of dimension `r`. -/
theorem map_norm_projection {T : F →L[ℝ] F} (hT : IsStarProjection T) {r : ℕ} (hr : Module.finrank ℝ T.range = r) :
    (ProbabilityTheory.stdGaussian F).map (fun x => ‖T x‖) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin r))).map norm := by
  obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.mp hT
  have h1 : (fun x => ‖T x‖) = (Norm.norm : T.range → ℝ) ∘ T.range.orthogonalProjectionOnto := by
    funext x
    conv_lhs => rw [h]
    rfl
  let e : T.range ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) := ((stdOrthonormalBasis ℝ T.range).reindex (finCongr hr)).repr
  have h2 : (Norm.norm : EuclideanSpace ℝ (Fin r) → ℝ) ∘ e = Norm.norm := funext fun x => e.norm_map x
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), map_orthogonalProjection, ← ProbabilityTheory.stdGaussian_map e,
    Measure.map_map (by fun_prop) (by fun_prop), h2]

end projection

omit [DecidableEq κ] in
theorem norm_toLp (v : κ → ℝ) : ‖WithLp.toLp 2 v‖ = √(v ⬝ᵥ v) := by
  rw [EuclideanSpace.norm_eq]
  simp [dotProduct, sq]

theorem isStarProjection_proj (Cov : Matrix κ κ ℝ) :
    IsStarProjection (toEuclideanCLM (n := κ) (𝕜 := ℝ) (proj Cov)) := by
  have h1 : IsSelfAdjoint (proj Cov) := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, proj_transpose]
  refine ⟨?_, h1.map _⟩
  rw [IsIdempotentElem, ← map_mul, proj_mul_proj]

theorem finrank_range_proj {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) :
    Module.finrank ℝ (toEuclideanCLM (n := κ) (𝕜 := ℝ) (proj Cov)).range = Cov.rank := by
  rw [← rank_proj hC, Matrix.rank_eq_finrank_range_toLin (proj Cov) (EuclideanSpace.basisFun κ ℝ).toBasis
    (EuclideanSpace.basisFun κ ℝ).toBasis]
  rfl

omit [IsProbabilityMeasure P] in
/-- A Gaussian vector with the covariance `Σ` is almost surely in the range of `Σ`. -/
theorem ae_proj {Cov : Matrix κ κ ℝ} {g : Ω → κ → ℝ} (hm : Measurable g)
    (hg : P.map (fun ω => WithLp.toLp 2 (g ω)) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ κ)).map (toEuclideanCLM (n := κ) (𝕜 := ℝ) (root Cov))) :
    ∀ᵐ ω ∂P, proj Cov *ᵥ g ω = g ω := by
  have hs : MeasurableSet {y : EuclideanSpace ℝ κ | toEuclideanCLM (n := κ) (𝕜 := ℝ) (proj Cov) y = y} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have h : ∀ᵐ y ∂(P.map (fun ω => WithLp.toLp 2 (g ω))), toEuclideanCLM (n := κ) (𝕜 := ℝ) (proj Cov) y = y := by
    rw [hg]
    refine (ae_map_iff (by fun_prop) hs).mpr (ae_of_all _ fun x => ?_)
    rw [← mul_apply_eq_comp, ← map_mul, proj_mul_root]
  filter_upwards [ae_of_ae_map (by fun_prop) h] with ω hω
  have := congrArg WithLp.ofLp hω
  simpa using this

omit [IsProbabilityMeasure P] in
/-- The law of the length of the whitened vector. -/
theorem law_whitened {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) {g : Ω → κ → ℝ} (hm : Measurable g)
    (hg : P.map (fun ω => WithLp.toLp 2 (g ω)) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ κ)).map (toEuclideanCLM (n := κ) (𝕜 := ℝ) (root Cov))) :
    P.map (fun ω => √((pinvSqrt Cov *ᵥ g ω) ⬝ᵥ (pinvSqrt Cov *ᵥ g ω))) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin Cov.rank))).map norm := by
  have h1 : (fun ω => √((pinvSqrt Cov *ᵥ g ω) ⬝ᵥ (pinvSqrt Cov *ᵥ g ω))) =
      (fun y => ‖toEuclideanCLM (n := κ) (𝕜 := ℝ) (pinvSqrt Cov) y‖) ∘ (fun ω => WithLp.toLp 2 (g ω)) := by
    funext ω
    rw [← norm_toLp]
    rfl
  have h2 : (fun y => ‖toEuclideanCLM (n := κ) (𝕜 := ℝ) (pinvSqrt Cov) y‖) ∘
      (toEuclideanCLM (n := κ) (𝕜 := ℝ) (root Cov)) = fun x => ‖toEuclideanCLM (n := κ) (𝕜 := ℝ) (proj Cov) x‖ := by
    funext x
    rw [Function.comp_apply, ← mul_apply_eq_comp, ← map_mul, pinvSqrt_comm_root, proj]
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), hg, Measure.map_map (by fun_prop) (by fun_prop), h2]
  exact map_norm_projection (isStarProjection_proj Cov) (finrank_range_proj hC)

/-- The tail of the length of a standard Gaussian vector. -/
theorem tail_norm (r : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin r))).map norm (Ici (√r + z)) ≤
      ENNReal.ofReal (rexp (-z ^ 2 / 2)) := by
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) measurableSet_Ici]
  have h := thm4_guard_gaussian_proof (Measure.pi fun _ : Fin r => ProbabilityTheory.gaussianReal 0 1) r r le_rfl
    (fun i x => x i) (fun i => measurable_pi_apply i)
    (ProbabilityTheory.iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id)
    (fun i => (measurePreserving_eval (fun _ : Fin r => ProbabilityTheory.gaussianReal 0 1) i).map_eq) z hz
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext x
  simp [EuclideanSpace.norm_eq]

/-- A direction with a positive guarded value forces a large statistic. -/
theorem lt_zRaw_of_guarded {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) {g : κ → ℝ} (hg : ∃ c, g = Cov *ᵥ c) {z : ℝ}
    {c : κ → ℝ} (h : 0 < guarded Cov g z c) : √(Fintype.card κ) + z < zRaw Cov g := by
  have h1 : (√(Fintype.card κ) + z) * √(c ⬝ᵥ (Cov *ᵥ c)) < c ⬝ᵥ g := by
    rcases lt_max_iff.mp h with h | h
    · exact absurd h (lt_irrefl _)
    · linarith
  have hc : Cov *ᵥ c ≠ 0 := by
    intro h0
    obtain ⟨c₀, rfl⟩ := hg
    have ht : Covᵀ = Cov := by
      have := hC.isHermitian
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    rw [h0, dotProduct_zero, Real.sqrt_zero, mul_zero, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, h0,
      zero_dotProduct] at h1
    exact lt_irrefl _ h1
  have hp := Real.sqrt_pos.mpr (dot_pos hC hc)
  exact (((lt_div_iff₀ hp).mpr h1).trans_le (div_le_div_of_nonneg_right (le_abs_self _) hp.le)).trans_le (le_zRaw hC hg hc)

end NoiseGuard

/-- **Theorem 4 (2)**, the threshold. Let `ĝ` be Gaussian with mean zero and a covariance `Σ ≠ 0` of rank `r`. Then `ĝ` is almost
surely in the range of `Σ`, `Z_raw` has the law `χ_r` of the length of a standard Gaussian vector in `ℝ^r`, and for `z ≥ 0`:
`P(Z_raw ≥ √r + z) ≤ exp(-z²/2)`, `P(Z_raw - √K ≥ z) ≤ exp(-z²/2)`, and the probability that `I_eff(c; z) > 0` for at least one
direction `c` is at most `exp(-z²/2)`. -/
theorem gaussian_guard {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) (h0 : Cov ≠ 0) {g : Ω → κ → ℝ} (hm : Measurable g)
    (hg : P.map (fun ω => WithLp.toLp 2 (g ω)) = ProbabilityTheory.multivariateGaussian 0 Cov) {z : ℝ} (hz : 0 ≤ z) :
    (∀ᵐ ω ∂P, ∃ c, g ω = Cov *ᵥ c) ∧
      P.map (fun ω => zRaw Cov (g ω)) = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin Cov.rank))).map norm ∧
      P {ω | √Cov.rank + z ≤ zRaw Cov (g ω)} ≤ ENNReal.ofReal (rexp (-z ^ 2 / 2)) ∧
      P {ω | z ≤ zRaw Cov (g ω) - √(Fintype.card κ)} ≤ ENNReal.ofReal (rexp (-z ^ 2 / 2)) ∧
      P {ω | ∃ c, 0 < guarded Cov (g ω) z c} ≤ ENNReal.ofReal (rexp (-z ^ 2 / 2)) := by
  have hg' : P.map (fun ω => WithLp.toLp 2 (g ω)) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ κ)).map (toEuclideanCLM (n := κ) (𝕜 := ℝ) (NoiseGuard.root Cov)) := by
    rw [hg, ProbabilityTheory.multivariateGaussian, NoiseGuard.root_eq_sqrt hC]
    simp only [zero_add]
  have h1 : ∀ᵐ ω ∂P, ∃ c, g ω = Cov *ᵥ c := by
    filter_upwards [NoiseGuard.ae_proj hm hg'] with ω hω
    refine ⟨pinvSqrt Cov *ᵥ (pinvSqrt Cov *ᵥ g ω), ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, NoiseGuard.mul_pinvSqrt_mul hC, hω]
  have h2 : (fun ω => zRaw Cov (g ω)) =ᵐ[P] fun ω => √((pinvSqrt Cov *ᵥ g ω) ⬝ᵥ (pinvSqrt Cov *ᵥ g ω)) := by
    filter_upwards [h1] with ω hω using zRaw_eq hC h0 hω
  have hlaw := NoiseGuard.law_whitened hC hm hg'
  have hmeas : Measurable fun ω => √((pinvSqrt Cov *ᵥ g ω) ⬝ᵥ (pinvSqrt Cov *ᵥ g ω)) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have h3 : P {ω | √Cov.rank + z ≤ zRaw Cov (g ω)} ≤ ENNReal.ofReal (rexp (-z ^ 2 / 2)) := by
    refine le_trans (le_of_eq ?_) (NoiseGuard.tail_norm Cov.rank hz)
    rw [← hlaw, Measure.map_apply hmeas measurableSet_Ici]
    refine measure_congr ?_
    filter_upwards [h2] with ω hω
    exact congrArg (fun t => √Cov.rank + z ≤ t) hω
  have hrank : √Cov.rank ≤ √(Fintype.card κ) := Real.sqrt_le_sqrt (by exact_mod_cast Cov.rank_le_card_width)
  refine ⟨h1, (Measure.map_congr h2).trans hlaw, h3, (measure_mono fun ω hω => ?_).trans h3, (measure_mono_ae ?_).trans h3⟩
  · have hω' : z ≤ zRaw Cov (g ω) - √(Fintype.card κ) := hω
    change √Cov.rank + z ≤ zRaw Cov (g ω)
    linarith
  · filter_upwards [h1] with ω hω h
    obtain ⟨c, hc⟩ := h
    have := NoiseGuard.lt_zRaw_of_guarded hC hω hc
    change √Cov.rank + z ≤ zRaw Cov (g ω)
    linarith

namespace NoiseGuard

local notation "γ" => ProbabilityTheory.gaussianReal 0 1

/-- The inequality of Cauchy and Schwarz for `f(x) - f(0) = ∫_0^x f'`: with `H' = f'²`, `(f(x) - f(0))² ≤ x (H(x) - H(0))`. -/
theorem sq_sub_le {f f' H : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hH : ∀ x, HasDerivAt H (f' x ^ 2) x) (x : ℝ) :
    (f x - f 0) ^ 2 ≤ x * (H x - H 0) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨s, hs⟩ : ∃ s, s * x = f x - f 0 := ⟨(f x - f 0) / x, div_mul_cancel₀ _ hx⟩
  have hmono : Monotone fun y => H y - 2 * s * f y + s ^ 2 * y := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun y => (f' y - s) ^ 2) (fun y => ?_) (fun y => sq_nonneg _)
    exact (((hH y).fun_sub ((hf y).const_mul (2 * s))).fun_add ((hasDerivAt_id' y).const_mul (s ^ 2))).congr_deriv (by ring)
  have hkey : 0 ≤ x * (H x - H 0 - s * (s * x)) := by
    rcases lt_or_gt_of_ne hx with h | h
    · have h1 := hmono h.le
      simp only [mul_zero, add_zero] at h1
      have h2 : H x - H 0 - s * (s * x) ≤ 0 := by linear_combination h1 - 2 * s * hs
      exact mul_nonneg_of_nonpos_of_nonpos h.le h2
    · have h1 := hmono h.le
      simp only [mul_zero, add_zero] at h1
      have h2 : 0 ≤ H x - H 0 - s * (s * x) := by linear_combination h1 + 2 * s * hs
      exact mul_nonneg h.le h2
  rw [← hs]
  linear_combination hkey

theorem hasDerivAt_pdf (x : ℝ) :
    HasDerivAt (ProbabilityTheory.gaussianPDFReal 0 1) (-x * ProbabilityTheory.gaussianPDFReal 0 1 x) x := by
  have h : HasDerivAt (fun y : ℝ => -(y - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-x) x := by
    refine ((((hasDerivAt_id' x).sub_const 0).fun_pow 2).fun_neg.div_const (2 * ((1 : NNReal) : ℝ))).congr_deriv ?_
    simp
    ring
  have h2 := h.exp.const_mul (√(2 * π * ((1 : NNReal) : ℝ)))⁻¹
  rw [ProbabilityTheory.gaussianPDFReal_def]
  convert h2 using 1
  ring

theorem integrable_gaussian_iff {f : ℝ → ℝ} :
    Integrable f γ ↔ Integrable (fun x => f x * ProbabilityTheory.gaussianPDFReal 0 1 x) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
  simp only [ProbabilityTheory.toReal_gaussianPDF]

/-- Integration by parts for the Gaussian measure. -/
theorem gaussian_parts {h h' : ℝ → ℝ} (hh : ∀ x, HasDerivAt h (h' x) x) (h1 : Integrable h γ) (h2 : Integrable h' γ)
    (h3 : Integrable (fun x => x * h x) γ) : ∫ x, x * h x ∂γ = ∫ x, h' x ∂γ := by
  have e : ∀ f : ℝ → ℝ, ∫ x, f x ∂γ = ∫ x, f x * ProbabilityTheory.gaussianPDFReal 0 1 x := by
    intro f
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, mul_comm]
  have i2 := integrable_gaussian_iff.mp h2
  have i3 := integrable_gaussian_iff.mp h3
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x => h x * ProbabilityTheory.gaussianPDFReal 0 1 x)
    (f' := fun x => h' x * ProbabilityTheory.gaussianPDFReal 0 1 x - x * h x * ProbabilityTheory.gaussianPDFReal 0 1 x)
    (fun x => by convert (hh x).mul (hasDerivAt_pdf x) using 1; ring) (i2.sub i3) (integrable_gaussian_iff.mp h1)
  rw [integral_sub i2 i3] at h0
  rw [e, e]
  linarith

theorem integrable_id_gaussian : Integrable (fun x : ℝ => x) γ :=
  (ProbabilityTheory.memLp_id_gaussianReal 1).integrable (by norm_num)

theorem integrable_sq_gaussian (m : ℝ) : Integrable (fun x : ℝ => (m + x) ^ 2) γ := by
  have h := (memLp_const (μ := γ) (p := 2) m).add (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  exact h.integrable_sq

/-- The inequality of Poincaré in one dimension for `x ↦ √(A + (m + x)²)`. -/
theorem one_dim {A : ℝ} (hA : 0 < A) (m : ℝ) :
    ∫ x, (√(A + (m + x) ^ 2) - √(A + (m + 0) ^ 2)) ^ 2 ∂γ ≤ ∫ x, (m + x) ^ 2 / (A + (m + x) ^ 2) ∂γ := by
  let H : ℝ → ℝ := fun x => x - √A * arctan ((m + x) / √A)
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA
  have hpos : ∀ x, 0 < A + (m + x) ^ 2 := fun x => by positivity
  have hf : ∀ x, HasDerivAt (fun x => √(A + (m + x) ^ 2)) ((m + x) / √(A + (m + x) ^ 2)) x := by
    intro x
    refine ((((hasDerivAt_id' x).const_add m).fun_pow 2).const_add A).sqrt (hpos x).ne' |>.congr_deriv ?_
    have := Real.sqrt_pos.mpr (hpos x)
    simp only [Nat.add_one_sub_one, pow_one, mul_one, Nat.cast_ofNat]
    field_simp
  have hsq : ∀ x, ((m + x) / √(A + (m + x) ^ 2)) ^ 2 = (m + x) ^ 2 / (A + (m + x) ^ 2) := by
    intro x
    rw [div_pow, Real.sq_sqrt (hpos x).le]
  have hH : ∀ x, HasDerivAt H (((m + x) / √(A + (m + x) ^ 2)) ^ 2) x := by
    intro x
    refine ((hasDerivAt_id' x).fun_sub ((((hasDerivAt_id' x).const_add m).div_const √A).arctan.const_mul √A)).congr_deriv ?_
    rw [hsq]
    have hp := hpos x
    have h2 : √A ^ 2 = A := Real.sq_sqrt hA.le
    rw [div_pow, h2]
    field_simp
    ring
  have hatan : ∀ y, |arctan y| ≤ π / 2 := fun y =>
    abs_le.mpr ⟨(neg_pi_div_two_lt_arctan y).le, (arctan_lt_pi_div_two y).le⟩
  have hHb : ∀ x, |H x - H 0| ≤ |x| + √A * π := by
    intro x
    have h1 := hatan ((m + x) / √A)
    have h2 := hatan ((m + 0) / √A)
    have h3 : H x - H 0 = x - √A * (arctan ((m + x) / √A) - arctan ((m + 0) / √A)) := by simp only [H]; ring
    rw [h3]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hsA]
    gcongr
    refine (abs_sub _ _).trans ?_
    linarith
  have hHc : Continuous fun x => H x - H 0 := by
    simp only [H]
    fun_prop
  have i1 : Integrable (fun x => H x - H 0) γ :=
    (integrable_id_gaussian.abs.add (integrable_const (√A * π))).mono' hHc.aestronglyMeasurable
      (ae_of_all _ fun x => hHb x)
  have i3 : Integrable (fun x => x * (H x - H 0)) γ := by
    have hi : Integrable (fun x : ℝ => (0 + x) ^ 2 + |x| * (√A * π)) γ :=
      (integrable_sq_gaussian 0).add (integrable_id_gaussian.abs.mul_const _)
    refine hi.mono' (continuous_id.mul hHc).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs, abs_mul, zero_add]
    refine (mul_le_mul_of_nonneg_left (hHb x) (abs_nonneg x)).trans (le_of_eq ?_)
    rw [← sq_abs]
    ring
  have hrc : Continuous fun x : ℝ => (m + x) ^ 2 / (A + (m + x) ^ 2) :=
    (by fun_prop : Continuous fun x : ℝ => (m + x) ^ 2).div (by fun_prop) fun x => (hpos x).ne'
  have i2 : Integrable (fun x => (m + x) ^ 2 / (A + (m + x) ^ 2)) γ := by
    refine (integrable_const (1 : ℝ)).mono' hrc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by have := hpos x; positivity)]
    exact (div_le_one (hpos x)).mpr (by linarith)
  have hparts := gaussian_parts (h := fun x => H x - H 0) (h' := fun x => (m + x) ^ 2 / (A + (m + x) ^ 2))
    (fun x => by rw [← hsq]; exact (hH x).sub_const _) i1 i2 i3
  rw [← hparts]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) i3 (ae_of_all _ fun x => ?_)
  exact sq_sub_le hf hH x

/-- For a nonnegative function `M` on a probability space: the variance of `√(δ + M)` is at most the mean of `M/(δ + M)`, for every
`δ > 0`. -/
structure Good {A : Type*} [MeasurableSpace A] (Q : Measure A) (M : A → ℝ) : Prop where
  meas : Measurable M
  nonneg : ∀ a, 0 ≤ M a
  int : Integrable M Q
  ineq : ∀ δ : ℝ, 0 < δ → ∫ a, (δ + M a) ∂Q - ∫ a, M a / (δ + M a) ∂Q ≤ (∫ a, √(δ + M a) ∂Q) ^ 2

theorem sq_integral_le {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q] {f : A → ℝ}
    (hf : Integrable f Q) (hf2 : Integrable (fun a => f a ^ 2) Q) (s : ℝ) :
    ∫ a, f a ^ 2 ∂Q - (∫ a, f a ∂Q) ^ 2 ≤ ∫ a, (f a - s) ^ 2 ∂Q := by
  have h : ∫ a, (f a - s) ^ 2 ∂Q = ∫ a, f a ^ 2 ∂Q - 2 * s * ∫ a, f a ∂Q + s ^ 2 := by
    have e : ∀ a, (f a - s) ^ 2 = f a ^ 2 - 2 * s * f a + s ^ 2 := fun a => by ring
    simp only [e]
    rw [integral_add (f := fun a => f a ^ 2 - 2 * s * f a) (hf2.sub (hf.const_mul _)) (integrable_const _),
      integral_sub hf2 (hf.const_mul _), integral_const_mul, integral_const]
    simp
  rw [h]
  nlinarith [sq_nonneg (∫ a, f a ∂Q - s)]

theorem integral_sq_le {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q] {f : A → ℝ}
    (hf : Integrable f Q) (hf2 : Integrable (fun a => f a ^ 2) Q) : (∫ a, f a ∂Q) ^ 2 ≤ ∫ a, f a ^ 2 ∂Q := by
  have h1 := sq_integral_le hf hf2 (∫ a, f a ∂Q)
  have h : ∫ a, (f a - ∫ a, f a ∂Q) ^ 2 ∂Q = ∫ a, f a ^ 2 ∂Q - (∫ a, f a ∂Q) ^ 2 := by
    generalize hs : ∫ a, f a ∂Q = s
    have e : ∀ a, (f a - s) ^ 2 = f a ^ 2 - 2 * s * f a + s ^ 2 := fun a => by ring
    simp only [e]
    rw [integral_add (f := fun a => f a ^ 2 - 2 * s * f a) (hf2.sub (hf.const_mul _)) (integrable_const _),
      integral_sub hf2 (hf.const_mul _), integral_const_mul, integral_const, hs]
    simp
    ring
  have h2 : 0 ≤ ∫ a, (f a - ∫ a, f a ∂Q) ^ 2 ∂Q := integral_nonneg fun _ => sq_nonneg _
  linarith

/-- The step of the induction on the dimension. -/
theorem good_step {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q] {M : A → ℝ} (hM : Good Q M)
    (m : ℝ) : Good ((γ).prod Q) (fun p : ℝ × A => (m + p.1) ^ 2 + M p.2) := by
  have hMm := hM.meas
  have hVi : Integrable (fun p : ℝ × A => (m + p.1) ^ 2) ((γ).prod Q) := (integrable_sq_gaussian m).comp_fst Q
  have hMi : Integrable (fun p : ℝ × A => M p.2) ((γ).prod Q) := hM.int.comp_snd γ
  refine ⟨by fun_prop, fun p => add_nonneg (sq_nonneg _) (hM.nonneg _), hVi.add hMi, fun δ hδ => ?_⟩
  let N : ℝ × A → ℝ := fun p => δ + ((m + p.1) ^ 2 + M p.2)
  have hNm : Measurable N := by fun_prop
  have hNpos : ∀ p, 0 < N p := fun p => by have := hM.nonneg p.2; positivity
  have hNi : Integrable N ((γ).prod Q) := (integrable_const δ).add (hVi.add hMi)
  have hNs : ∀ x, Integrable (fun a => N (x, a)) Q := fun x =>
    (integrable_const δ).add ((integrable_const ((m + x) ^ 2)).add hM.int)
  have hsqrt : ∀ p, √(N p) ≤ 1 + N p := fun p => by
    have := hNpos p
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hRi : Integrable (fun p => √(N p)) ((γ).prod Q) :=
    ((integrable_const (1 : ℝ)).add hNi).mono' hNm.sqrt.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hsqrt p)
  have hRs : ∀ x, Integrable (fun a => √(N (x, a))) Q := fun x =>
    ((integrable_const (1 : ℝ)).add (hNs x)).mono' (hNm.comp measurable_prodMk_left).sqrt.aestronglyMeasurable
      (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hsqrt (x, a))
  have hB1 : Integrable (fun p : ℝ × A => (m + p.1) ^ 2 / N p) ((γ).prod Q) := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.div (by fun_prop) hNm).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have := hNpos p
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one this).mpr (by have := hM.nonneg p.2; simp only [N]; linarith)
  have hB2 : Integrable (fun p : ℝ × A => M p.2 / N p) ((γ).prod Q) := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.div (by fun_prop) hNm).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have := hNpos p
    rw [Real.norm_of_nonneg (div_nonneg (hM.nonneg _) this.le)]
    exact (div_le_one this).mpr (by have := sq_nonneg (m + p.1); simp only [N]; linarith)
  let g : ℝ → ℝ := fun x => ∫ a, √(N (x, a)) ∂Q
  have hg : Integrable g γ := hRi.integral_prod_left
  have hR2 : ∀ p, √(N p) ^ 2 = N p := fun p => Real.sq_sqrt (hNpos p).le
  have hjen : ∀ x, g x ^ 2 ≤ ∫ a, N (x, a) ∂Q := fun x => by
    refine (integral_sq_le (hRs x) (by simpa only [hR2] using hNs x)).trans (le_of_eq ?_)
    simp only [hR2]
  have hg2 : Integrable (fun x => g x ^ 2) γ :=
    hNi.integral_prod_left.mono' (hg.aestronglyMeasurable.pow 2) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hjen x)
  -- the induction hypothesis on the lines
  have h1 : ∫ p, N p ∂((γ).prod Q) - ∫ p, M p.2 / N p ∂((γ).prod Q) ≤ ∫ x, g x ^ 2 ∂γ := by
    rw [integral_prod _ hNi, integral_prod _ hB2, ← integral_sub hNi.integral_prod_left hB2.integral_prod_left]
    refine integral_mono (hNi.integral_prod_left.sub hB2.integral_prod_left) hg2 fun x => ?_
    have h := hM.ineq (δ + (m + x) ^ 2) (by positivity)
    simpa only [N, g, add_assoc] using h
  -- the variance of the partial mean
  let K : ℝ × A → ℝ := fun p => (√(N p) - √(N (0, p.2))) ^ 2
  have hN0 : Integrable (fun p : ℝ × A => N (0, p.2)) ((γ).prod Q) := (hNs 0).comp_snd γ
  have hKb : ∀ p, K p ≤ 2 * N p + 2 * N (0, p.2) := fun p => by
    simp only [K]
    nlinarith [hR2 p, hR2 (0, p.2), sq_nonneg (√(N p) + √(N (0, p.2)))]
  have hKm : Measurable K := by fun_prop
  have hKi : Integrable K ((γ).prod Q) :=
    ((hNi.const_mul 2).add (hN0.const_mul 2)).mono' hKm.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hKb p)
  have hKs : ∀ x, Integrable (fun a => K (x, a)) Q := fun x =>
    (((hNs x).const_mul 2).add ((hNs 0).const_mul 2)).mono' (hKm.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hKb (x, a))
  have h2 : ∀ x, (g x - g 0) ^ 2 ≤ ∫ a, K (x, a) ∂Q := fun x => by
    simp only [g]
    rw [← integral_sub (hRs x) (hRs 0)]
    exact integral_sq_le ((hRs x).sub (hRs 0)) (hKs x)
  have h3 : ∫ x, (g x - g 0) ^ 2 ∂γ ≤ ∫ p, K p ∂((γ).prod Q) := by
    rw [integral_prod _ hKi]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hKi.integral_prod_left (ae_of_all _ h2)
  have h4 : ∫ p, K p ∂((γ).prod Q) ≤ ∫ p, (m + p.1) ^ 2 / N p ∂((γ).prod Q) := by
    rw [integral_prod_symm _ hKi, integral_prod_symm _ hB1]
    refine integral_mono hKi.integral_prod_right hB1.integral_prod_right fun a => ?_
    have h := one_dim (A := δ + M a) (by have := hM.nonneg a; positivity) m
    have e : ∀ x, δ + M a + (m + x) ^ 2 = N (x, a) := fun x => by simp only [N]; ring
    simpa only [e] using h
  have h5 := sq_integral_le hg hg2 (g 0)
  have h6 : ∫ p, √(N p) ∂((γ).prod Q) = ∫ x, g x ∂γ := integral_prod _ hRi
  have h7 : ∫ p : ℝ × A, ((m + p.1) ^ 2 + M p.2) / N p ∂((γ).prod Q) =
      ∫ p, (m + p.1) ^ 2 / N p ∂((γ).prod Q) + ∫ p, M p.2 / N p ∂((γ).prod Q) := by
    rw [← integral_add hB1 hB2]
    simp only [add_div]
  change ∫ p, N p ∂((γ).prod Q) - ∫ p : ℝ × A, ((m + p.1) ^ 2 + M p.2) / N p ∂((γ).prod Q) ≤
    (∫ p, √(N p) ∂((γ).prod Q)) ^ 2
  rw [h6, h7]
  linarith

theorem good_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {P : Measure A} {Q : Measure B} (e : A ≃ᵐ B)
    (he : MeasurePreserving e P Q) {M : B → ℝ} (hM : Good Q M) : Good P (fun a => M (e a)) := by
  refine ⟨hM.meas.comp e.measurable, fun a => hM.nonneg _, he.integrable_comp_of_integrable hM.int, fun δ hδ => ?_⟩
  have h := hM.ineq δ hδ
  rwa [← he.integral_comp' (fun b => δ + M b), ← he.integral_comp' (fun b => M b / (δ + M b)),
    ← he.integral_comp' (fun b => √(δ + M b))] at h

theorem good_pi (r : ℕ) (m : Fin r → ℝ) :
    Good (Measure.pi fun _ : Fin r => γ) (fun x => ∑ i, (m i + x i) ^ 2) := by
  induction r with
  | zero =>
    refine ⟨by fun_prop, fun a => by simp, by simp, fun δ hδ => ?_⟩
    simp [Real.sq_sqrt hδ.le]
  | succ r ih =>
    have h := good_comp _ (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => γ) 0)
      (good_step (ih fun i => m i.succ) (m 0))
    convert h using 1
    funext x
    rw [Fin.sum_univ_succ]
    rfl

/-- The variance of the length of a Gaussian vector is at most `1`. -/
theorem mean_sq_sub_one_le (r : ℕ) (m : Fin r → ℝ) :
    ∫ x, ∑ i, (m i + x i) ^ 2 ∂(Measure.pi fun _ : Fin r => γ) - 1 ≤
      (∫ x, √(∑ i, (m i + x i) ^ 2) ∂(Measure.pi fun _ : Fin r => γ)) ^ 2 := by
  set Q := Measure.pi fun _ : Fin r => γ
  set M : (Fin r → ℝ) → ℝ := fun x => ∑ i, (m i + x i) ^ 2
  have hM : Good Q M := good_pi r m
  have hMm := hM.meas
  have hRi : Integrable (fun x => √(M x)) Q :=
    ((integrable_const (1 : ℝ)).add hM.int).mono' hM.meas.sqrt.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have := hM.nonneg x
      exact Real.sqrt_le_iff.mpr ⟨by simpa using by positivity, by simp only [Pi.add_apply]; nlinarith⟩)
  have key : ∀ t : ℝ, 0 < t → ∫ x, M x ∂Q - 1 ≤ (t + ∫ x, √(M x) ∂Q) ^ 2 := by
    intro t ht
    have h := hM.ineq (t ^ 2) (by positivity)
    have hp : ∀ x, 0 < t ^ 2 + M x := fun x => by have := hM.nonneg x; positivity
    have h1 : ∫ x, M x / (t ^ 2 + M x) ∂Q ≤ 1 := by
      have h0 : ∫ x, M x / (t ^ 2 + M x) ∂Q ≤ ∫ _, (1 : ℝ) ∂Q :=
        integral_mono_of_nonneg (ae_of_all _ fun x => div_nonneg (hM.nonneg x) (hp x).le) (integrable_const _)
          (ae_of_all _ fun x => (div_le_one (hp x)).mpr (by have := sq_nonneg t; linarith))
      simpa using h0
    have h2 : ∫ x, (t ^ 2 + M x) ∂Q = t ^ 2 + ∫ x, M x ∂Q := by
      rw [integral_add (integrable_const _) hM.int]
      simp
    have h3 : ∫ x, √(t ^ 2 + M x) ∂Q ≤ t + ∫ x, √(M x) ∂Q := by
      have h0 : ∫ x, √(t ^ 2 + M x) ∂Q ≤ ∫ x, (t + √(M x)) ∂Q :=
        integral_mono_of_nonneg (ae_of_all _ fun x => Real.sqrt_nonneg _) ((integrable_const _).add hRi)
          (ae_of_all _ fun x => Real.sqrt_le_iff.mpr ⟨by positivity, by
            have h1 := Real.sq_sqrt (hM.nonneg x)
            nlinarith [mul_nonneg ht.le (Real.sqrt_nonneg (M x))]⟩)
      rw [integral_add (integrable_const _) hRi] at h0
      simpa using h0
    have h4 : 0 ≤ ∫ x, √(t ^ 2 + M x) ∂Q := integral_nonneg fun _ => Real.sqrt_nonneg _
    have h5 := pow_le_pow_left₀ h4 h3 2
    nlinarith [sq_nonneg t]
  have hlim : Tendsto (fun t : ℝ => (t + ∫ x, √(M x) ∂Q) ^ 2) (𝓝[>] 0) (𝓝 ((0 + ∫ x, √(M x) ∂Q) ^ 2)) :=
    ((by fun_prop : Continuous fun t : ℝ => (t + ∫ x, √(M x) ∂Q) ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_add] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => key t ht)

end NoiseGuard

/-- **Theorem 4 (2)**, with a signal: the length of a Gaussian vector in `ℝ^r` with identity covariance and any mean `μ`, the law
`χ_r(μ)`, has a standard deviation of at most `1`. -/
theorem chi_deviation_le (r : ℕ) (μ : EuclideanSpace ℝ (Fin r)) :
    √(ProbabilityTheory.variance (fun x => ‖μ + x‖) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin r)))) ≤ 1 := by
  refine Real.sqrt_le_one.mpr ?_
  have hn : ∀ x : Fin r → ℝ, ‖μ + WithLp.toLp 2 x‖ = √(∑ i, (μ i + x i) ^ 2) := by
    intro x
    rw [EuclideanSpace.norm_eq]
    simp
  have hM := NoiseGuard.good_pi r fun i => μ i
  have hp : ∀ x : Fin r → ℝ, √(∑ i, (μ i + x i) ^ 2) ^ 2 = ∑ i, (μ i + x i) ^ 2 := fun x => Real.sq_sqrt (hM.nonneg x)
  have hMm := hM.meas
  have hL : MemLp (fun x : Fin r → ℝ => √(∑ i, (μ i + x i) ^ 2)) 2
      (Measure.pi fun _ : Fin r => ProbabilityTheory.gaussianReal 0 1) := by
    refine (memLp_two_iff_integrable_sq hMm.sqrt.aestronglyMeasurable).mpr ?_
    simpa only [hp] using hM.int
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian, ProbabilityTheory.variance_map (by fun_prop) (by fun_prop)]
  have he : (fun x : EuclideanSpace ℝ (Fin r) => ‖μ + x‖) ∘ (WithLp.toLp 2) =
      fun x : Fin r → ℝ => √(∑ i, (μ i + x i) ^ 2) := funext hn
  rw [he, ProbabilityTheory.variance_eq_sub hL]
  simp only [Pi.pow_apply, hp]
  have := NoiseGuard.mean_sq_sub_one_le r fun i => μ i
  linarith

namespace NoiseGuard

/-- The law of a linear combination of independent Gaussian variables with mean zero. -/
theorem law_sum {A : Type*} [DecidableEq A] {ε : A → Ω → ℝ} (hm : ∀ a, Measurable (ε a))
    (hi : ProbabilityTheory.iIndepFun ε P) {σ : A → ℝ}
    (hε : ∀ a, P.map (ε a) = ProbabilityTheory.gaussianReal 0 (σ a ^ 2).toNNReal) (m : A → ℝ) (S : Finset A) :
    P.map (fun ω => ∑ a ∈ S, m a * ε a ω) =
      ProbabilityTheory.gaussianReal 0 (∑ a ∈ S, (m a * σ a) ^ 2).toNNReal := by
  have hind : ProbabilityTheory.iIndepFun (fun a ω => m a * ε a ω) P :=
    hi.comp (fun a (x : ℝ) => m a * x) (by intro a; fun_prop)
  have hmm : ∀ a, Measurable (fun ω => m a * ε a ω) := fun a => (hm a).const_mul _
  have hlaw : ∀ a, P.map (fun ω => m a * ε a ω) =
      ProbabilityTheory.gaussianReal 0 ((m a * σ a) ^ 2).toNNReal := by
    intro a
    have h := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := (σ a ^ 2).toNNReal) (m a)
    rw [← hε a, Measure.map_map (by fun_prop) (hm a)] at h
    refine h.trans ?_
    congr 1
    · simp
    · ext
      simp [Real.coe_toNNReal _ (sq_nonneg _), mul_pow, mul_nonneg (sq_nonneg (m a)) (sq_nonneg (σ a))]
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have h1 := hind.indepFun_finsetSum_of_notMem hmm ha
    have h2 := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun h1
      ⟨by fun_prop, by rw [← ih]; congr 1; ext ω; simp⟩ ⟨(hmm a).aemeasurable, hlaw a⟩
    simp only [Finset.sum_insert ha]
    rw [Real.toNNReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _), add_comm ((m a * σ a) ^ 2).toNNReal]
    simp only [add_zero] at h2
    rw [← h2]
    congr 1
    ext ω
    simp [add_comm]

/-- If two variables are independent, and for almost every value `x` of the first the law of `F x Y` is `ν`, then the law of
`F X Y` is `ν`. -/
theorem law_of_freeze {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {X : Ω → A} {Y : Ω → B} (hX : Measurable X)
    (hY : Measurable Y) (hXY : ProbabilityTheory.IndepFun X Y P) {F : A × B → ℝ} (hF : Measurable F) {ν : Measure ℝ}
    (h : ∀ᵐ x ∂(P.map X), P.map (fun ω => F (x, Y ω)) = ν) : P.map (fun ω => F (X ω, Y ω)) = ν := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hjoint := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY
  have he : P.map (fun ω => F (X ω, Y ω)) = ((P.map X).prod (P.map Y)).map F := by
    rw [← hjoint, Measure.map_map hF (hX.prodMk hY)]
    rfl
  rw [he]
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs)]
  have hc : ∀ᵐ x ∂(P.map X), (P.map Y) (Prod.mk x ⁻¹' (F ⁻¹' s)) = ν s := by
    filter_upwards [h] with x hx
    have hFx : Measurable fun ω => F (x, Y ω) := hF.comp (measurable_prodMk_left.comp hY)
    rw [← hx, Measure.map_apply hY (measurable_prodMk_left (hF hs)), Measure.map_apply hFx hs]
    rfl
  rw [lintegral_congr_ae hc, lintegral_const, measure_univ, mul_one]

/-- The weight of a pixel component in the held-out value. -/
@[expose] noncomputable def weight (dA : ℝ) (w : κ → ι → Fin 2 → ℝ) (Bz : ι → ℝ) (c : κ → ℝ) (a : ι × Fin 2) : ℝ :=
  2 * (dA / (4 * π)) * ((∑ k, c k * w k a.1 a.2) * Bz a.1)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem splitValue_eq (dA : ℝ) (w : κ → ι → Fin 2 → ℝ) (Bz : ι → ℝ) (O : Finset ι) (bH : ι × Fin 2 → ℝ) (c : κ → ℝ) :
    splitValue dA w Bz O bH c = ∑ a ∈ O ×ˢ Finset.univ, weight dA w Bz c a * bH a := by
  rw [splitValue, Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight]
  ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem splitDeviation_eq (dA : ℝ) (w : κ → ι → Fin 2 → ℝ) (Bz : ι → ℝ) (O : Finset ι) (σH : ι × Fin 2 → ℝ) (c : κ → ℝ) :
    splitDeviation dA w Bz O σH c = √(∑ a ∈ O ×ˢ Finset.univ, (weight dA w Bz c a * σH a) ^ 2) := by
  rw [splitDeviation, Finset.sum_product, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight]
  ring

omit [Fintype ι] [DecidableEq κ] in
/-- For fixed coefficients the normalized value on a set of pixels is a standard Gaussian. -/
theorem law_split_fixed (dA : ℝ) (w : κ → ι → Fin 2 → ℝ) (Bz : ι → ℝ) (O : Finset ι) {σH : ι × Fin 2 → ℝ}
    {ε : ι × Fin 2 → Ω → ℝ} (hm : ∀ a, Measurable (ε a)) (hi : ProbabilityTheory.iIndepFun ε P)
    (hε : ∀ a, P.map (ε a) = ProbabilityTheory.gaussianReal 0 (σH a ^ 2).toNNReal) (c : κ → ℝ)
    (hc : 0 < splitDeviation dA w Bz O σH c) :
    P.map (fun ω => splitValue dA w Bz O (fun a => ε a ω) c / splitDeviation dA w Bz O σH c) =
      ProbabilityTheory.gaussianReal 0 1 := by
  have h := law_sum hm hi hε (weight dA w Bz c) (O ×ˢ Finset.univ)
  have hd := ProbabilityTheory.gaussianReal_map_div_const (μ := 0)
    (v := (∑ a ∈ O ×ˢ Finset.univ, (weight dA w Bz c a * σH a) ^ 2).toNNReal) (splitDeviation dA w Bz O σH c)
  rw [← h, Measure.map_map (by fun_prop) (by fun_prop)] at hd
  simp only [splitValue_eq]
  refine Eq.trans hd ?_
  have hs : 0 ≤ ∑ a ∈ O ×ˢ Finset.univ, (weight dA w Bz c a * σH a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  congr 1
  · simp
  · ext
    rw [NNReal.coe_div, Real.coe_toNNReal _ hs]
    have h2 : splitDeviation dA w Bz O σH c ^ 2 = ∑ a ∈ O ×ˢ Finset.univ, (weight dA w Bz c a * σH a) ^ 2 := by
      rw [splitDeviation_eq, Real.sq_sqrt hs]
    rw [← h2]
    exact div_self (by positivity)

end NoiseGuard

/-- **Theorem 4 (3).** Let the residual `b̃_H` be noise: independent Gaussian errors with mean zero in all pixels, for any given
vertical field `B_z`. A field equal to the potential field of the cutout, measured without error in `B_z`, is such a case. If the
coefficients `ĉ` are a measurable function of the errors on the pixels in `E`, and the deviation on the other pixels is almost
surely positive, then `Z_oos = I_o(ĉ)/σ_o(ĉ)` is a standard Gaussian. -/
theorem split_standard_gaussian (dA : ℝ) (w : κ → ι → Fin 2 → ℝ) (Bz : ι → ℝ) (E : Finset ι) {σH : ι × Fin 2 → ℝ}
    {ε : ι × Fin 2 → Ω → ℝ} (hm : ∀ a, Measurable (ε a)) (hi : ProbabilityTheory.iIndepFun ε P)
    (hε : ∀ a, P.map (ε a) = ProbabilityTheory.gaussianReal 0 (σH a ^ 2).toNNReal) {c : (E × Fin 2 → ℝ) → κ → ℝ}
    (hc : Measurable c) (hσ : ∀ᵐ ω ∂P, 0 < splitDeviation dA w Bz Eᶜ σH (c fun a => ε (a.1, a.2) ω)) :
    P.map (fun ω => splitValue dA w Bz Eᶜ (fun a => ε a ω) (c fun a => ε (a.1, a.2) ω) /
        splitDeviation dA w Bz Eᶜ σH (c fun a => ε (a.1, a.2) ω)) = ProbabilityTheory.gaussianReal 0 1 := by
  classical
  let X : Ω → (E × Fin 2 → ℝ) := fun ω a => ε (a.1, a.2) ω
  let Y : Ω → (ι × Fin 2 → ℝ) := fun ω a => if a.1 ∈ E then 0 else ε a ω
  have hX : Measurable X := measurable_pi_iff.mpr fun a => hm _
  have hY : Measurable Y := measurable_pi_iff.mpr fun a => by
    by_cases h : a.1 ∈ E
    · simp [Y, h]
    · simpa [Y, h] using hm a
  let S : Finset (ι × Fin 2) := E ×ˢ Finset.univ
  let T : Finset (ι × Fin 2) := Eᶜ ×ˢ Finset.univ
  have hST : Disjoint S T := Finset.disjoint_product.mpr (Or.inl disjoint_compl_right)
  have hXY : ProbabilityTheory.IndepFun X Y P := by
    have h := hi.indepFun_finset S T hST hm
    let φ : (S → ℝ) → (E × Fin 2 → ℝ) := fun x a => x ⟨(a.1, a.2), by simp [S]⟩
    let ψ : (T → ℝ) → (ι × Fin 2 → ℝ) := fun y a => if h : a.1 ∈ E then 0 else y ⟨a, by simp [T, h]⟩
    have hφ : Measurable φ := measurable_pi_iff.mpr fun a => measurable_pi_apply _
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun a => by
      by_cases h : a.1 ∈ E
      · simp [ψ, h]
      · simpa [ψ, h] using measurable_pi_apply _
    have h' := h.comp hφ hψ
    have hYe : Y = ψ ∘ fun ω (a : T) => ε a ω := by
      funext ω a
      by_cases h : a.1 ∈ E <;> simp [Y, ψ, h]
    rw [hYe]
    exact h'
  have hval : ∀ (ω : Ω) (b : κ → ℝ), splitValue dA w Bz Eᶜ (Y ω) b = splitValue dA w Bz Eᶜ (fun a => ε a ω) b := by
    intro ω b
    simp only [NoiseGuard.splitValue_eq]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h : a.1 ∉ E := by simpa using ha
    simp [Y, h]
  let F : (E × Fin 2 → ℝ) × (ι × Fin 2 → ℝ) → ℝ := fun p =>
    splitValue dA w Bz Eᶜ p.2 (c p.1) / splitDeviation dA w Bz Eᶜ σH (c p.1)
  have hdev : Measurable fun x => splitDeviation dA w Bz Eᶜ σH (c x) := by
    simp only [NoiseGuard.splitDeviation_eq, NoiseGuard.weight]
    fun_prop
  have hF : Measurable F := by
    simp only [F, NoiseGuard.splitValue_eq, NoiseGuard.splitDeviation_eq, NoiseGuard.weight]
    fun_prop
  have key := NoiseGuard.law_of_freeze (P := P) (ν := ProbabilityTheory.gaussianReal 0 1) hX hY hXY hF ?_
  · simpa only [F, hval] using key
  · have hae : ∀ᵐ x ∂(P.map X), 0 < splitDeviation dA w Bz Eᶜ σH (c x) :=
      (ae_map_iff hX.aemeasurable (measurableSet_lt measurable_const hdev)).mpr hσ
    filter_upwards [hae] with x hx
    simp only [F, hval]
    exact NoiseGuard.law_split_fixed dA w Bz Eᶜ hm hi hε (c x) hx

end SolarMHSVirial
