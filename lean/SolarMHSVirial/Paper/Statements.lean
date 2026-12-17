-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Defs.Basic
public import SolarMHSVirial.Proofs.ShearBox
public import SolarMHSVirial.Proofs.ShearFlow
public import SolarMHSVirial.Proofs.ShearLayer
public import SolarMHSVirial.Proofs.ShearScalar
public import SolarMHSVirial.Proofs.ShearTaylor
public import SolarMHSVirial.Proofs.ShearWitness
public import SolarMHSVirial.Proofs.Thm4
public import SolarMHSVirial.Proofs.Thm1
public import SolarMHSVirial.Proofs.Harmonic
public import SolarMHSVirial.Proofs.Jump
public import SolarMHSVirial.Proofs.Kernels
public import SolarMHSVirial.Proofs.Lemma0Sec2
public import SolarMHSVirial.Proofs.GaussianGuard

/-!
# Paper statements for "Horizontal Shear Breaks the Force-Free Barrier in Solar Coronal Free
Energy"

One declaration per formalized claim, named by the lemma, theorem, part or display of the paper.

Integration-by-parts identities over the cutout box `Ω_B = [a, b] ⊂ ℝ³` are stated for classical
fields: differentiable in the open box, with a flux continuous on the closed box and integrable
volume terms. Integral inequalities are stated on an arbitrary measure space, with the weak
identity they use as a named hypothesis `hI` (proved for the box by the identity rows).
-/

@[expose] public section

namespace SolarMHSVirial

open Matrix Real MeasureTheory Filter Topology

/-! ## Section 2 and Lemma 0 -/

/-- Section 2 and Lemma 0(1): `∇·T_M(B) = (1/4π)(∇×B)×B` where `∇·B = 0`;
hence `∇·T_M(B) = 0` where also `∇×B = 0`. -/
theorem sec2_divStress (B : Vec3 → Vec3) (x : Vec3) (hB : DifferentiableAt ℝ B x)
    (hdiv : div B x = 0) :
    divMat (fun y => maxwellStress (B y)) x = (1 / (4 * π)) • (crossProduct (curl B x) (B x)) ∧
      (curl B x = 0 → divMat (fun y => maxwellStress (B y)) x = 0) :=
  sec2_divStress_proof B x hB hdiv

/-- Lemma 0(1): in the open half-space `z > 0`, the potential field (3) of `B_z` restricted to a set
`U ⊆ Γ₀` (for `U = Σ₀` the cutout field `B_pot^{Σ₀}`) is differentiable, divergence-free and
curl-free, so `∇·T_M(B_pot^U) = 0` (the hypothesis `hpot` of the identity rows). -/
theorem lem0_1_cutout_potential (U : Set (Fin 2 → ℝ)) (hU : MeasurableSet U)
    (Bz : (Fin 2 → ℝ) → ℝ) (hBz : IntegrableOn Bz U) (r : Vec3) (hr : 0 < r 2) :
    DifferentiableAt ℝ (potFieldOn U Bz) r ∧ div (potFieldOn U Bz) r = 0 ∧
      curl (potFieldOn U Bz) r = 0 ∧
      divMat (fun y => maxwellStress (potFieldOn U Bz y)) r = 0 :=
  lem0_1_cutout_potential_proof U hU Bz hBz r hr

/-- Lemma 0(1): the Poisson jump relation — at an interior point `s₀` of `U` where `B_z` is
continuous, `B^U_{pot,z}(s₀, z) → B_z(s₀)` as `z → 0⁺`, whether or not the net flux over `U`
vanishes: the interior one-sided trace of `b̃_z` on `Σ₀` is zero. (The identity rows' hypothesis `hbt0`
is about the field extended to `Σ₀` by this trace; at the edges of `Σ₀` the test field vanishes.) -/
theorem lem0_1_jump (U : Set (Fin 2 → ℝ)) (hU : MeasurableSet U) (Bz : (Fin 2 → ℝ) → ℝ)
    (hBz : IntegrableOn Bz U) (s0 : Fin 2 → ℝ) (hs0 : s0 ∈ interior U) (hc : ContinuousAt Bz s0) :
    Tendsto (fun z : ℝ => potFieldOn U Bz (photo s0 + z • zhat) 2) (𝓝[>] 0) (𝓝 (Bz s0)) :=
  lem0_1_jump_proof U hU Bz hBz s0 hs0 hc

/-- Lemma 0(2), Eq. (4): `√E_free ≥ √E_free(Ω_B) ≥ max(0, √Ẽ_free(Ω_B) − √E_ext(Ω_B))`,
with `b̃ = b + B_ext`. -/
theorem lem0_2_triangle {α : Type*} [MeasurableSpace α] (μ : Measure α) (Ω : Set α)
    (hΩ : MeasurableSet Ω) (b Bext : α → Vec3) (hb : MemLp b 2 μ) (hext : MemLp Bext 2 μ) :
    Real.sqrt (energy (μ.restrict Ω) b) ≤ Real.sqrt (energy μ b) ∧
      max 0 (Real.sqrt (energy (μ.restrict Ω) (b + Bext)) -
          Real.sqrt (energy (μ.restrict Ω) Bext)) ≤ Real.sqrt (energy (μ.restrict Ω) b) :=
  lem0_2_triangle_proof μ Ω hΩ b Bext hb hext

/-- Lemma 0(2): exterior flux at distance at least `D` gives
`|B_ext(r)| ≤ Φ_ext/(2π D²)`. -/
theorem lem0_2_dipole_tail (U : Set (Fin 2 → ℝ)) (hU : MeasurableSet U)
    (Bz : (Fin 2 → ℝ) → ℝ) (hBz : IntegrableOn Bz U) (r : Vec3) (D : ℝ) (hD : 0 < D)
    (hdist : ∀ s ∈ U, D ≤ eucl (r - photo s)) :
    eucl (potFieldOn U Bz r) ≤ (∫ s in U, |Bz s|) / (2 * π * D ^ 2) :=
  lem0_2_dipole_tail_proof U hU Bz hBz r D hD hdist

/-- Lemma 0(2): `E_ext(Ω_B) ≤ Φ_ext² |Ω_B| / (32 π³ D⁴)`. -/
theorem lem0_2_ext_energy (Ω : Set Vec3) (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤)
    (U : Set (Fin 2 → ℝ)) (hU : MeasurableSet U) (Bz : (Fin 2 → ℝ) → ℝ)
    (hBz : IntegrableOn Bz U) (D : ℝ) (hD : 0 < D)
    (hdist : ∀ r ∈ Ω, ∀ s ∈ U, D ≤ eucl (r - photo s)) :
    energy (volume.restrict Ω) (potFieldOn U Bz) ≤
      (∫ s in U, |Bz s|) ^ 2 * volume.real Ω / (32 * π ^ 3 * D ^ 4) :=
  lem0_2_ext_energy_proof Ω hΩ hfin U hU Bz hBz D hD hdist

/-- Lemma 0(2): quiet-Sun exterior flux `|B_z| ≤ B_qs` at horizontal distance in
`[D, 2R_⊙]` from every point of `Ω_B` gives `E_ext(Ω_B) ≤ (1/8π) B_qs² |Ω_B| ln²(2R_⊙/D)`. -/
theorem lem0_2_quietSun (Ω : Set Vec3) (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤)
    (U : Set (Fin 2 → ℝ)) (hU : MeasurableSet U) (Bz : (Fin 2 → ℝ) → ℝ)
    (hBz : IntegrableOn Bz U) (Bqs Rsun D : ℝ) (hD : 0 < D) (hDR : D ≤ 2 * Rsun)
    (hqs : ∀ s ∈ U, |Bz s| ≤ Bqs)
    (hann : ∀ r ∈ Ω, ∀ s ∈ U, D ≤ eucl (photo ![r 0, r 1] - photo s) ∧
      eucl (photo ![r 0, r 1] - photo s) ≤ 2 * Rsun) :
    energy (volume.restrict Ω) (potFieldOn U Bz) ≤
      (1 / (8 * π)) * Bqs ^ 2 * volume.real Ω * Real.log (2 * Rsun / D) ^ 2 :=
  lem0_2_quietSun_proof Ω hΩ hfin U hU Bz hBz Bqs Rsun D hD hDR hqs hann

/-- Lemma 0(3), Eq. (5), `G_x`: for `z > 0`,
`(1/2π) ∫∫ u/r³ du dv` over the pixel equals the closed form. -/
theorem lem0_3_Gx (u1 u2 v1 v2 z : ℝ) (hz : 0 < z) :
    (1 / (2 * π)) * ∫ v in v1..v2, ∫ u in u1..u2, u / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) =
      Gx u1 u2 v1 v2 z :=
  lem0_3_Gx_proof u1 u2 v1 v2 z hz

/-- Lemma 0(3), Eq. (5), `G_y`. -/
theorem lem0_3_Gy (u1 u2 v1 v2 z : ℝ) (hz : 0 < z) :
    (1 / (2 * π)) * ∫ v in v1..v2, ∫ u in u1..u2, v / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) =
      Gy u1 u2 v1 v2 z :=
  lem0_3_Gy_proof u1 u2 v1 v2 z hz

/-- Lemma 0(3), Eq. (5), `G_z`, via `∂_u∂_v arctan(uv/(zr)) = z/r³`. -/
theorem lem0_3_Gz (u1 u2 v1 v2 z : ℝ) (hz : 0 < z) :
    (1 / (2 * π)) * ∫ v in v1..v2, ∫ u in u1..u2, z / (u ^ 2 + v ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) =
      Gz u1 u2 v1 v2 z :=
  lem0_3_Gz_proof u1 u2 v1 v2 z hz

/-- Lemma 0(3): on the self-pixel `G_x = G_y = 0`, and `G_z → 1` as `z → 0⁺`. -/
theorem lem0_3_self_pixel (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∀ z, 0 < z → Gx (-a) a (-b) b z = 0 ∧ Gy (-a) a (-b) b z = 0) ∧
      Tendsto (fun z => Gz (-a) a (-b) b z) (𝓝[>] 0) (𝓝 1) :=
  lem0_3_self_pixel_proof a b ha hb

/-- Lemma 0(3): the self-cell slope term
`−(∂_x B_z/2π) ∫∫_{pixel} u²/(u² + v²)^{3/2} = −(Δy/π) arsinh(Δx/Δy) ∂_x B_z`. -/
theorem lem0_3_self_slope (dx dy dBz : ℝ) (hx : 0 < dx) (hy : 0 < dy) :
    -(dBz / (2 * π)) *
        ∫ q in Set.Icc (-(dx / 2)) (dx / 2) ×ˢ Set.Icc (-(dy / 2)) (dy / 2),
          q.1 ^ 2 / (q.1 ^ 2 + q.2 ^ 2) ^ (3 / 2 : ℝ) =
      -(dy / π) * arsinh (dx / dy) * dBz :=
  lem0_3_self_slope_proof dx dy dBz hx hy

/-! ## Theorem 1 (radial cavity profile) -/

/-- Proof of Theorem 1: `u j₀(u) − 3 j₁(u) = −u j₂(u)`. -/
theorem thm1_bessel_identity (u : ℝ) (hu : u ≠ 0) : u * sj0 u - 3 * sj1 u = -(u * sj2 u) :=
  thm1_bessel_identity_proof u hu

/-- Proof of Theorem 1: `Φ(r) = −(4π c₀/α²) r² + C r j₁(α r)` solves
`Φ'' − 2Φ/r² + α² Φ = −4π c₀ r²` for `r > 0`, and `Φ(r) → 0` as `r → 0⁺`. -/
theorem thm1_ode (c0 α C : ℝ) (hα : α ≠ 0) :
    (∀ r, 0 < r →
      deriv (deriv (cavityPhi c0 α C)) r - 2 / r ^ 2 * cavityPhi c0 α C r +
          α ^ 2 * cavityPhi c0 α C r = -4 * π * c0 * r ^ 2) ∧
      Tendsto (cavityPhi c0 α C) (𝓝[>] 0) (𝓝 0) :=
  thm1_ode_proof c0 α C hα

/-- Proof of Theorem 1: `Φ(R) = 0` fixes `C = 4π c₀ R/(α² j₁(αR))`, and then
`Φ'(R) = 0 ⟺ j₂(αR) = 0`. -/
theorem thm1_boundary (c0 α R C : ℝ) (hc0 : c0 ≠ 0) (hα : 0 < α) (hR : 0 < R)
    (h1 : sj1 (α * R) ≠ 0) :
    (cavityPhi c0 α C R = 0 ↔ C = 4 * π * c0 * R / (α ^ 2 * sj1 (α * R))) ∧
      (C = 4 * π * c0 * R / (α ^ 2 * sj1 (α * R)) →
        (deriv (cavityPhi c0 α C) R = 0 ↔ sj2 (α * R) = 0)) :=
  thm1_boundary_proof c0 α R C hc0 hα hR h1

/-- Theorem 1, Eq. (6): with `α = u/R`, the profile (6) is the regular solution
with `C = 4π c₀ R/(α² j₁(αR))`. -/
theorem thm1_eq6 (c0 R u : ℝ) (hR : 0 < R) (hu : 0 < u) (h1 : sj1 u ≠ 0) :
    cavityProfile c0 R u = cavityPhi c0 (u / R) (4 * π * c0 * R / ((u / R) ^ 2 * sj1 u)) :=
  thm1_eq6_proof c0 R u hR hu h1

/-- Theorem 1: the first positive root `u₁ ≈ 5.763459` of `j₂`, with `j₁(u₁) ≈ −0.16555 ≠ 0`. -/
theorem thm1_first_root :
    ∃ u1 : ℝ, 5.763459 < u1 ∧ u1 < 5.76346 ∧ sj2 u1 = 0 ∧
      -0.165555 < sj1 u1 ∧ sj1 u1 < -0.165545 ∧ ∀ u : ℝ, 0 < u → u < u1 → sj2 u ≠ 0 :=
  thm1_first_root_proof

/-! ## Section 3.2 and Theorem 2A -/

/-- Section 3.2: the strain of `w = (−∂_y ψ, ∂_x ψ, 0)` has the printed entries
and is traceless; `∇·w = 0`. -/
theorem sec32_strain (ψ : Vec3 → ℝ) (hψ : ContDiff ℝ 2 ψ) (x : Vec3) :
    symJac (testField ψ) x =
        !![-(pd2 ψ x 0 1), (pd2 ψ x 0 0 - pd2 ψ x 1 1) / 2, -(pd2 ψ x 1 2) / 2;
           (pd2 ψ x 0 0 - pd2 ψ x 1 1) / 2, pd2 ψ x 0 1, pd2 ψ x 0 2 / 2;
           -(pd2 ψ x 1 2) / 2, pd2 ψ x 0 2 / 2, 0] ∧
      (symJac (testField ψ) x).trace = 0 ∧ div (testField ψ) x = 0 :=
  sec32_strain_proof ψ hψ x

/-- Proof of Theorem 2A: `T_M(B_pot + b̃) = T_M(B_pot) + L_pot(b̃) + T_M(b̃)`. -/
theorem thm2A_stress_split (Bp b : Vec3) :
    maxwellStress (Bp + b) = maxwellStress Bp + linStress Bp b + maxwellStress b :=
  thm2A_stress_split_proof Bp b

/-- Proof of Theorem 2A: for a symmetric traceless `S`,
`L_pot : S = (1/2π) b̃ᵀ S B_pot`, `T_M(b̃) : S = (1/4π) b̃ᵀ S b̃`, `(p I₃) : S = 0`. -/
theorem thm2A_contractions (Bp b : Vec3) (S : Mat3) (hS : S.IsSymm) (htr : S.trace = 0)
    (p : ℝ) :
    frob (linStress Bp b) S = (1 / (2 * π)) * (b ⬝ᵥ (S *ᵥ Bp)) ∧
      frob (maxwellStress b) S = (1 / (4 * π)) * (b ⬝ᵥ (S *ᵥ b)) ∧
      frob (p • (1 : Mat3)) S = 0 :=
  thm2A_contractions_proof Bp b S hS htr p

/-- Proof of Theorem 2A: on `Σ₀`, where `w_z = 0` and `b̃_z = 0`,
`w·T_M(b̃)ẑ = 0`, `w·L_pot(b̃)ẑ = (1/4π)(w_H·b̃_H) B_z`, `w·(p I₃)ẑ = 0`. -/
theorem thm2A_boundary_terms (Bp b w : Vec3) (p : ℝ) (hw : w 2 = 0) (hb : b 2 = 0) :
    w ⬝ᵥ (maxwellStress b *ᵥ zhat) = 0 ∧
      w ⬝ᵥ (linStress Bp b *ᵥ zhat) = (1 / (4 * π)) * ((w 0 * b 0 + w 1 * b 1) * Bp 2) ∧
      w ⬝ᵥ ((p • (1 : Mat3)) *ᵥ zhat) = 0 :=
  thm2A_boundary_terms_proof Bp b w p hw hb

/-- Theorem 2A(1), Eq. (7), for classical fields on the box
`Ω_B = [a, b]` with bottom face `Σ₀` at `z = a₂`: for `B = B_pot + b̃` solving (1) with any
pressure `p`, density `ρ` and gravity `g`, `∇·T_M(B_pot) = 0`, `b̃_z = 0` on `Σ₀`, and a test field
`w = (−∂_y ψ, ∂_x ψ, 0)` vanishing on `∂Ω_B \ Σ₀`,
`(1/4π) ∫_{Σ₀} (w_H·b̃_H) B_z = −∫_{Ω_B} ((1/2π) b̃ᵀ S_w B_pot + (1/4π) b̃ᵀ S_w b̃)`. -/
theorem thm2A_weak_identity (a b : Vec3) (hab : a ≤ b) (Bp bt : Vec3 → Vec3)
    (p rho : Vec3 → ℝ) (g : ℝ → ℝ) (ψ : Vec3 → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hdiff : ∀ x ∈ openBox a b,
      DifferentiableAt ℝ Bp x ∧ DifferentiableAt ℝ bt x ∧ DifferentiableAt ℝ p x)
    (hMHS : ∀ x ∈ openBox a b,
      divMat (fun y => maxwellStress (Bp y + bt y) - p y • (1 : Mat3)) x = (rho x * g (x 2)) • zhat)
    (hpot : ∀ x ∈ openBox a b, divMat (fun y => maxwellStress (Bp y)) x = 0)
    (hw0 : ∀ x ∈ Set.Icc a b,
      (x 0 = a 0 ∨ x 0 = b 0 ∨ x 1 = a 1 ∨ x 1 = b 1 ∨ x 2 = b 2) → testField ψ x = 0)
    (hbt0 : ∀ x ∈ Set.Icc a b, x 2 = a 2 → bt x 2 = 0)
    (hcont : ContinuousOn (fun x => (maxwellStress (Bp x + bt x) - maxwellStress (Bp x) -
      p x • (1 : Mat3)) *ᵥ testField ψ x) (Set.Icc a b))
    (hint1 : IntegrableOn (fun x => bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ Bp x)) (Set.Icc a b))
    (hint2 : IntegrableOn (fun x => bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ bt x)) (Set.Icc a b)) :
    (1 / (4 * π)) * boxBottomIntegral a b (fun x =>
        (testField ψ x 0 * bt x 0 + testField ψ x 1 * bt x 1) * (Bp x 2 + bt x 2)) =
      -∫ x in Set.Icc a b, ((1 / (2 * π)) * (bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ Bp x)) +
        (1 / (4 * π)) * (bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ bt x))) :=
  thm2A_weak_identity_proof a b hab Bp bt p rho g ψ hψ hdiff hMHS hpot hw0 hbt0 hcont hint1 hint2

/-- Theorem 2A(2): if `|I| ≤ C₁ √E + C₂ E` then `E ≥ E_LB^{(C₁,C₂)}`, and the
bound is positive whenever `I ≠ 0`. -/
theorem thm2A_root_bound (C1 C2 I E : ℝ) (hC1 : 0 ≤ C1) (hC2 : 0 < C2) (hE : 0 ≤ E)
    (h : |I| ≤ C1 * Real.sqrt E + C2 * E) :
    closedFormLB C1 C2 I ≤ E ∧ (I ≠ 0 → 0 < closedFormLB C1 C2 I) :=
  thm2A_root_bound_proof C1 C2 I E hC1 hC2 hE h

/-- Theorem 2A(2), Eq. (8): from the weak identity (7) (hypothesis `hI`),
`Ẽ_free ≥ E_LB^{(C₁,C₂)}(w)` with `C₁ = √((2/π) ∫ |S_w B_pot|²)` and `C₂ = 2s` for any bound `s`
on `|vᵀ S_w v| / |v|²` (`s = ‖S_w‖_{L∞,op}`); the bound is positive when `I ≠ 0` and `s > 0`. -/
theorem thm2A_closed_form {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (bt Bp : α → Vec3) (S : α → Mat3) (s : ℝ) (hs : 0 ≤ s)
    (hbt : MemLp bt 2 μ) (hSBp : MemLp (fun x => S x *ᵥ Bp x) 2 μ)
    (hSm : AEStronglyMeasurable S μ)
    (hSb : ∀ x v, |v ⬝ᵥ (S x *ᵥ v)| ≤ s * (v ⬝ᵥ v)) (I : ℝ)
    (hI : I = -∫ x, ((1 / (2 * π)) * (bt x ⬝ᵥ (S x *ᵥ Bp x)) +
      (1 / (4 * π)) * (bt x ⬝ᵥ (S x *ᵥ bt x))) ∂μ) :
    closedFormLB (Real.sqrt ((2 / π) * ∫ x, (S x *ᵥ Bp x) ⬝ᵥ (S x *ᵥ Bp x) ∂μ)) (2 * s) I ≤
        energy μ bt ∧
      (0 < s → I ≠ 0 →
        0 < closedFormLB (Real.sqrt ((2 / π) * ∫ x, (S x *ᵥ Bp x) ⬝ᵥ (S x *ᵥ Bp x) ∂μ))
          (2 * s) I) :=
  thm2A_closed_form_proof μ bt Bp S s hs hbt hSBp hSm hSb I hI

/-- Theorem 2A(3), Eq. (9): `E_pol ≥ E_pot > 0`, `E_tor ≥ 0`,
`0 ≤ W_sh ≤ 2√(E_tor E_pol)` and `E_free = E_pol + E_tor − E_pot` give `E_free ≥` (9). -/
theorem thm2A_arcade (W Epot Epol Etor Efree : ℝ) (hEpot : 0 < Epot) (hpol : Epot ≤ Epol)
    (htor : 0 ≤ Etor) (hW : 0 ≤ W) (hWb : W ≤ 2 * Real.sqrt (Etor * Epol))
    (hfree : Efree = Epol + Etor - Epot) : arcadeLB W Epot ≤ Efree :=
  thm2A_arcade_proof W Epot Epol Etor Efree hEpot hpol htor hW hWb hfree

/-- Theorem 2A(3): `(1/4π) ∫∫ |B_y| |B_pol| ≤ 2 √(E_tor E_pol)`. -/
theorem thm2A_arcade_cs {α : Type*} [MeasurableSpace α] (μ : Measure α) (By : α → ℝ)
    (Bpol : α → Vec3) (hBy : MemLp By 2 μ) (hBpol : MemLp Bpol 2 μ) :
    (1 / (4 * π)) * ∫ x, |By x| * eucl (Bpol x) ∂μ ≤
      2 * Real.sqrt (((1 / (8 * π)) * ∫ x, By x ^ 2 ∂μ) * energy μ Bpol) :=
  thm2A_arcade_cs_proof μ By Bpol hBy hBpol

/-! ## Theorem 2B and Eq. (11') -/

/-- Proof of Theorem 2B: completing the square, `bᵀA b + 2 qᵀb ≥ −qᵀA⁻¹q` for
`A ≻ 0`. -/
theorem thm2B_complete_square (A : Mat3) (hA : A.PosDef) (b q : Vec3) :
    -(q ⬝ᵥ (A⁻¹ *ᵥ q)) ≤ b ⬝ᵥ (A *ᵥ b) + 2 * (q ⬝ᵥ b) :=
  thm2B_complete_square_proof A hA b q

/-- Proof of Theorem 2B, pointwise: for `I₃ + 2S ≻ 0`,
`(1/8π)|b̃|² + (1/2π) b̃ᵀS B_pot + (1/4π) b̃ᵀS b̃ ≥ −(1/2π)(S B_pot)ᵀ(I₃ + 2S)⁻¹(S B_pot)`. -/
theorem thm2B_pointwise (S : Mat3) (hS : S.IsSymm) (hA : (1 + (2 : ℝ) • S).PosDef)
    (b Bp : Vec3) :
    -(1 / (2 * π)) * ((S *ᵥ Bp) ⬝ᵥ ((1 + (2 : ℝ) • S)⁻¹ *ᵥ (S *ᵥ Bp))) ≤
      (1 / (8 * π)) * (b ⬝ᵥ b) + (1 / (2 * π)) * (b ⬝ᵥ (S *ᵥ Bp)) +
        (1 / (4 * π)) * (b ⬝ᵥ (S *ᵥ b)) :=
  thm2B_pointwise_proof S hS hA b Bp

/-- Theorem 2B, Eq. (10): from the weak identity (7) (hypothesis `hI`)
and `I₃ + 2S ≻ 0` pointwise, `Ẽ_free ≥ 𝒥(w̃)`. -/
theorem thm2B_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) (bt Bp : α → Vec3)
    (S : α → Mat3) (hS : ∀ x, (S x).IsSymm) (hA : ∀ x, (1 + (2 : ℝ) • S x).PosDef)
    (hbb : Integrable (fun x => bt x ⬝ᵥ bt x) μ)
    (h1 : Integrable (fun x => bt x ⬝ᵥ (S x *ᵥ Bp x)) μ)
    (h2 : Integrable (fun x => bt x ⬝ᵥ (S x *ᵥ bt x)) μ)
    (hpen : Integrable (fun x => (S x *ᵥ Bp x) ⬝ᵥ ((1 + (2 : ℝ) • S x)⁻¹ *ᵥ (S x *ᵥ Bp x))) μ)
    (I : ℝ) (hI : I = -∫ x, ((1 / (2 * π)) * (bt x ⬝ᵥ (S x *ᵥ Bp x)) +
      (1 / (4 * π)) * (bt x ⬝ᵥ (S x *ᵥ bt x))) ∂μ) :
    I - (1 / (2 * π)) *
        ∫ x, (S x *ᵥ Bp x) ⬝ᵥ ((1 + (2 : ℝ) • S x)⁻¹ *ᵥ (S x *ᵥ Bp x)) ∂μ ≤ energy μ bt :=
  thm2B_bound_proof μ bt Bp S hS hA hbb h1 h2 hpen I hI

/-- Theorem 2B, Eq. (11): for `A ≻ 0`, the `4 × 4` block `[[A, q], [qᵀ, t]]`
is positive semidefinite iff `t ≥ qᵀ A⁻¹ q` (Schur complement). -/
theorem thm2B_schur_lmi (A : Mat3) (hA : A.PosDef) (q : Vec3) (t : ℝ) :
    (schurBlock A q t).PosSemidef ↔ q ⬝ᵥ (A⁻¹ *ᵥ q) ≤ t :=
  thm2B_schur_lmi_proof A hA q t

/-- Theorem 2B: concavity of the pointwise integrand of `𝒥`,
`S ↦ −(S v)ᵀ(I₃ + 2S)⁻¹(S v)`, on the convex set `{S symmetric : I₃ + 2S ≻ 0}`. -/
theorem thm2B_concave (v : Vec3) (S1 S2 : Mat3) (h1 : S1.IsSymm) (h2 : S2.IsSymm)
    (hp1 : (1 + (2 : ℝ) • S1).PosDef) (hp2 : (1 + (2 : ℝ) • S2).PosDef) (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    (1 + (2 : ℝ) • (θ • S1 + (1 - θ) • S2)).PosDef ∧
      θ * (-((S1 *ᵥ v) ⬝ᵥ ((1 + (2 : ℝ) • S1)⁻¹ *ᵥ (S1 *ᵥ v)))) +
          (1 - θ) * (-((S2 *ᵥ v) ⬝ᵥ ((1 + (2 : ℝ) • S2)⁻¹ *ᵥ (S2 *ᵥ v)))) ≤
        -(((θ • S1 + (1 - θ) • S2) *ᵥ v) ⬝ᵥ
          ((1 + (2 : ℝ) • (θ • S1 + (1 - θ) • S2))⁻¹ *ᵥ ((θ • S1 + (1 - θ) • S2) *ᵥ v))) :=
  thm2B_concave_proof v S1 S2 h1 h2 hp1 hp2 θ hθ0 hθ1

section WeylTaylor

/- The elementwise norm on `Mat3` only gives `fderiv` and `ContDiff` a normed space to live in;
derivatives do not depend on the choice of norm. -/
open scoped Matrix.Norms.Elementwise

/-- Eq. (11'): Weyl's inequality and Taylor's theorem on a cell
`C_i = [rᵢ − h, rᵢ + h]` bound `λ_min(I₃ + 2γ S(r))` from below for all `r ∈ C_i`; stated with
quadratic forms (`m ≤ λ_min(S(rᵢ))`, `d_a ≥ ‖∂_a S(rᵢ)‖_op`, `H_ab ≥ sup_{C_i} ‖∂_a∂_b S‖_op`). -/
theorem eq11p_weyl_taylor (S : Vec3 → Mat3) (hS : ContDiff ℝ 2 S) (hsym : ∀ x, (S x).IsSymm)
    (ri h : Vec3) (hh : 0 ≤ h) (m : ℝ) (hm : ∀ v, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (S ri *ᵥ v))
    (d : Fin 3 → ℝ)
    (hd : ∀ a v, |v ⬝ᵥ (fderiv ℝ S ri (Pi.single a 1) *ᵥ v)| ≤ d a * (v ⬝ᵥ v))
    (H : Fin 3 → Fin 3 → ℝ)
    (hH : ∀ y ∈ Set.Icc (ri - h) (ri + h), ∀ a c v,
      |v ⬝ᵥ (fderiv ℝ (fun z => fderiv ℝ S z (Pi.single c 1)) y (Pi.single a 1) *ᵥ v)| ≤
        H a c * (v ⬝ᵥ v))
    (γ : ℝ) (hγ : 0 ≤ γ) (x : Vec3) (hx : x ∈ Set.Icc (ri - h) (ri + h)) (v : Vec3) :
    (1 + 2 * γ * (m - ∑ a, h a * d a - (1 / 2) * ∑ a, ∑ c, h a * h c * H a c)) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ ((1 + (2 * γ) • S x) *ᵥ v) :=
  eq11p_weyl_taylor_proof S hS hsym ri h hh m hm d hd H hH γ hγ x hx v

end WeylTaylor

/-! ## Theorem 2C -/

/-- Proof of Theorem 2C: a symmetric traceless `S` with `I₃ + 2S ≻ 0` has
`|vᵀ S v| < |v|²` for `v ≠ 0` (`‖S‖_op < 1`). -/
theorem thm2C_opnorm (S : Mat3) (hS : S.IsSymm) (htr : S.trace = 0)
    (hA : (1 + (2 : ℝ) • S).PosDef) (v : Vec3) (hv : v ≠ 0) :
    |v ⬝ᵥ (S *ᵥ v)| < v ⬝ᵥ v :=
  thm2C_opnorm_proof S hS htr hA v hv

/-- Theorem 2C, Eq. (2) contracted, for classical fields on the box: with a
steady flow `v` (`v_z = 0` on `Σ₀`) the weak identity (7) gains `+∫ ρ vᵀ S_w v`. -/
theorem thm2C_weak_identity (a b : Vec3) (hab : a ≤ b) (Bp bt vel : Vec3 → Vec3)
    (p rho : Vec3 → ℝ) (g : ℝ → ℝ) (ψ : Vec3 → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hdiff : ∀ x ∈ openBox a b,
      DifferentiableAt ℝ Bp x ∧ DifferentiableAt ℝ bt x ∧ DifferentiableAt ℝ p x ∧
        DifferentiableAt ℝ rho x ∧ DifferentiableAt ℝ vel x)
    (hMHD : ∀ x ∈ openBox a b,
      divMat (fun y => maxwellStress (Bp y + bt y) - rho y • vecMulVec (vel y) (vel y) -
        p y • (1 : Mat3)) x = (rho x * g (x 2)) • zhat)
    (hpot : ∀ x ∈ openBox a b, divMat (fun y => maxwellStress (Bp y)) x = 0)
    (hw0 : ∀ x ∈ Set.Icc a b,
      (x 0 = a 0 ∨ x 0 = b 0 ∨ x 1 = a 1 ∨ x 1 = b 1 ∨ x 2 = b 2) → testField ψ x = 0)
    (hbt0 : ∀ x ∈ Set.Icc a b, x 2 = a 2 → bt x 2 = 0)
    (hv0 : ∀ x ∈ Set.Icc a b, x 2 = a 2 → vel x 2 = 0)
    (hcont : ContinuousOn (fun x => (maxwellStress (Bp x + bt x) - maxwellStress (Bp x) -
      rho x • vecMulVec (vel x) (vel x) - p x • (1 : Mat3)) *ᵥ testField ψ x) (Set.Icc a b))
    (hint1 : IntegrableOn (fun x => bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ Bp x)) (Set.Icc a b))
    (hint2 : IntegrableOn (fun x => bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ bt x)) (Set.Icc a b))
    (hint3 : IntegrableOn (fun x => rho x * (vel x ⬝ᵥ (symJac (testField ψ) x *ᵥ vel x)))
      (Set.Icc a b)) :
    (1 / (4 * π)) * boxBottomIntegral a b (fun x =>
        (testField ψ x 0 * bt x 0 + testField ψ x 1 * bt x 1) * (Bp x 2 + bt x 2)) =
      -(∫ x in Set.Icc a b, ((1 / (2 * π)) * (bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ Bp x)) +
          (1 / (4 * π)) * (bt x ⬝ᵥ (symJac (testField ψ) x *ᵥ bt x)))) +
        ∫ x in Set.Icc a b, rho x * (vel x ⬝ᵥ (symJac (testField ψ) x *ᵥ vel x)) :=
  thm2C_weak_identity_proof a b hab Bp bt vel p rho g ψ hψ hdiff hMHD hpot hw0 hbt0 hv0 hcont hint1 hint2 hint3

/-- Theorem 2C, Eq. (12): from the flow identity (hypothesis `hI`), with `ρ ≥ 0` and
`|vᵀ S v| ≤ s|v|²`, `Ẽ_free + 2 s E_kin ≥ 𝒥(w̃)`. -/
theorem thm2C_flow_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (bt Bp vel : α → Vec3) (rho : α → ℝ) (hrho : ∀ x, 0 ≤ rho x) (S : α → Mat3)
    (hS : ∀ x, (S x).IsSymm) (hA : ∀ x, (1 + (2 : ℝ) • S x).PosDef) (s : ℝ)
    (hs : ∀ x v, |v ⬝ᵥ (S x *ᵥ v)| ≤ s * (v ⬝ᵥ v))
    (hbb : Integrable (fun x => bt x ⬝ᵥ bt x) μ)
    (h1 : Integrable (fun x => bt x ⬝ᵥ (S x *ᵥ Bp x)) μ)
    (h2 : Integrable (fun x => bt x ⬝ᵥ (S x *ᵥ bt x)) μ)
    (hpen : Integrable (fun x => (S x *ᵥ Bp x) ⬝ᵥ ((1 + (2 : ℝ) • S x)⁻¹ *ᵥ (S x *ᵥ Bp x))) μ)
    (hkin : Integrable (fun x => rho x * (vel x ⬝ᵥ vel x)) μ)
    (hflow : Integrable (fun x => rho x * (vel x ⬝ᵥ (S x *ᵥ vel x))) μ)
    (I : ℝ) (hI : I = -(∫ x, ((1 / (2 * π)) * (bt x ⬝ᵥ (S x *ᵥ Bp x)) +
      (1 / (4 * π)) * (bt x ⬝ᵥ (S x *ᵥ bt x))) ∂μ) +
        ∫ x, rho x * (vel x ⬝ᵥ (S x *ᵥ vel x)) ∂μ) :
    I - (1 / (2 * π)) *
        ∫ x, (S x *ᵥ Bp x) ⬝ᵥ ((1 + (2 : ℝ) • S x)⁻¹ *ᵥ (S x *ᵥ Bp x)) ∂μ ≤
      energy μ bt + 2 * s * ((1 / 2) * ∫ x, rho x * (vel x ⬝ᵥ vel x) ∂μ) :=
  thm2C_flow_bound_proof μ bt Bp vel rho hrho S hS hA s hs hbb h1 h2 hpen hkin hflow I hI

/-! ## Theorem 3 -/

/-- Theorem 3(1): `[[Q, B], [Bᵀ, 1]] ⪰ 0` gives `Q − BBᵀ ⪰ 0` and a nonnegative
objective density `Tr Q − 2 B_pot·B + |B_pot|²`. -/
theorem thm3_objective_nonneg (Q : Mat3) (B Bp : Vec3) (hQ : (momentMatrix Q B).PosSemidef) :
    (Q - vecMulVec B B).PosSemidef ∧ 0 ≤ Q.trace - 2 * (Bp ⬝ᵥ B) + Bp ⬝ᵥ Bp :=
  thm3_objective_nonneg_proof Q B Bp hQ

/-- Theorem 3(1): a physical field (`Q = BBᵀ`) is LMI-feasible and its objective
density is `|B − B_pot|² = |b̃|²`, so `Ẽ_free ≥ E_LB^Shor`. -/
theorem thm3_physical (B Bp : Vec3) :
    (momentMatrix (vecMulVec B B) B).PosSemidef ∧
      (vecMulVec B B).trace - 2 * (Bp ⬝ᵥ B) + Bp ⬝ᵥ Bp = (B - Bp) ⬝ᵥ (B - Bp) :=
  thm3_physical_proof B Bp

/-- Theorem 3(1): zero slack `Q = BBᵀ` iff the augmented moment matrix has rank 1. -/
theorem thm3_rank_one (Q : Mat3) (B : Vec3) :
    (momentMatrix Q B).rank = 1 ↔ Q = vecMulVec B B :=
  thm3_rank_one_proof Q B

/-- Theorem 3(1): `Q* = diag(1, 0, 0)`, `B* = (½, 0, 0)` has rank-1 `Q*`, is
LMI-feasible, and has nonzero slack. -/
theorem thm3_counterexample :
    (!![1, 0, 0; 0, 0, 0; 0, 0, 0] : Mat3).rank = 1 ∧
      (momentMatrix !![1, 0, 0; 0, 0, 0; 0, 0, 0] ![1 / 2, 0, 0]).PosSemidef ∧
      (!![1, 0, 0; 0, 0, 0; 0, 0, 0] : Mat3) ≠ vecMulVec ![1 / 2, 0, 0] ![1 / 2, 0, 0] :=
  thm3_counterexample_proof

/-- Theorem 3(2), pinned weak identity, for classical fields on the box: with
`∇·(T_M(Q) − p I₃) = ρ g ẑ`, `∇·T_M(B_pot) = 0`, pinned `(Q ẑ)_H = B_{obs,z} B_{obs,H}` and
`B_{pot,z} = B_{obs,z}` on `Σ₀`, the boundary term is `𝓘(w)`:
`(1/4π) ∫_{Σ₀} (w_H·(B_{obs,H} − B_{pot,H})) B_{obs,z} = −(1/4π) ∫_{Ω_B} (Q − B_pot B_potᵀ) : S_w`. -/
theorem thm3_pinned_identity (a b : Vec3) (hab : a ≤ b) (Q : Vec3 → Mat3)
    (hQsym : ∀ x, (Q x).IsSymm) (Bp Bobs : Vec3 → Vec3) (p rho : Vec3 → ℝ) (g : ℝ → ℝ)
    (ψ : Vec3 → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (hdiff : ∀ x ∈ openBox a b,
      DifferentiableAt ℝ Q x ∧ DifferentiableAt ℝ Bp x ∧ DifferentiableAt ℝ p x)
    (hMHS : ∀ x ∈ openBox a b,
      divMat (fun y => liftedStress (Q y) - p y • (1 : Mat3)) x = (rho x * g (x 2)) • zhat)
    (hpot : ∀ x ∈ openBox a b, divMat (fun y => maxwellStress (Bp y)) x = 0)
    (hw0 : ∀ x ∈ Set.Icc a b,
      (x 0 = a 0 ∨ x 0 = b 0 ∨ x 1 = a 1 ∨ x 1 = b 1 ∨ x 2 = b 2) → testField ψ x = 0)
    (hpin : ∀ x ∈ Set.Icc a b, x 2 = a 2 →
      Q x 0 2 = Bobs x 2 * Bobs x 0 ∧ Q x 1 2 = Bobs x 2 * Bobs x 1 ∧ Bp x 2 = Bobs x 2)
    (hcont : ContinuousOn (fun x => (liftedStress (Q x) - maxwellStress (Bp x) -
      p x • (1 : Mat3)) *ᵥ testField ψ x) (Set.Icc a b))
    (hint : IntegrableOn (fun x => frob (Q x - vecMulVec (Bp x) (Bp x)) (symJac (testField ψ) x))
      (Set.Icc a b)) :
    (1 / (4 * π)) * boxBottomIntegral a b (fun x =>
        (testField ψ x 0 * (Bobs x 0 - Bp x 0) + testField ψ x 1 * (Bobs x 1 - Bp x 1)) *
          Bobs x 2) =
      -(1 / (4 * π)) *
        ∫ x in Set.Icc a b, frob (Q x - vecMulVec (Bp x) (Bp x)) (symJac (testField ψ) x) :=
  thm3_pinned_identity_proof a b hab Q hQsym Bp Bobs p rho g ψ hψ hdiff hMHS hpot hw0 hpin hcont hint

/-- Proof of Theorem 3(2), pointwise: for `[[Q, B], [Bᵀ, 1]] ⪰ 0`, symmetric `S` and
`I₃ + 2S ≻ 0`, `(1/8π)(Tr Q − 2B_pot·B + |B_pot|²) + (1/4π)(Q − B_pot B_potᵀ) : S ≥
−(1/2π)(S B_pot)ᵀ(I₃ + 2S)⁻¹(S B_pot)`. -/
theorem thm3_dual_pointwise (Q S : Mat3) (B Bp : Vec3) (hQ : (momentMatrix Q B).PosSemidef)
    (hS : S.IsSymm) (hA : (1 + (2 : ℝ) • S).PosDef) :
    -(1 / (2 * π)) * ((S *ᵥ Bp) ⬝ᵥ ((1 + (2 : ℝ) • S)⁻¹ *ᵥ (S *ᵥ Bp))) ≤
      (1 / (8 * π)) * (Q.trace - 2 * (Bp ⬝ᵥ B) + Bp ⬝ᵥ Bp) +
        (1 / (4 * π)) * frob (Q - vecMulVec Bp Bp) S :=
  thm3_dual_pointwise_proof Q S B Bp hQ hS hA

/-- Theorem 3(2), Eq. (14), `E_LB^Shor(𝒦_MHS^free) ≥ 𝒥(w̃)`: every LMI-feasible
`(B, Q)` whose pinned weak identity holds (hypothesis `hI`) has objective at least `𝒥(w̃)`. -/
theorem thm3_weak_duality {α : Type*} [MeasurableSpace α] (μ : Measure α) (Q S : α → Mat3)
    (B Bp : α → Vec3) (hQ : ∀ x, (momentMatrix (Q x) (B x)).PosSemidef) (hS : ∀ x, (S x).IsSymm)
    (hA : ∀ x, (1 + (2 : ℝ) • S x).PosDef)
    (hobj : Integrable (fun x => (Q x).trace - 2 * (Bp x ⬝ᵥ B x) + Bp x ⬝ᵥ Bp x) μ)
    (hfrob : Integrable (fun x => frob (Q x - vecMulVec (Bp x) (Bp x)) (S x)) μ)
    (hpen : Integrable (fun x => (S x *ᵥ Bp x) ⬝ᵥ ((1 + (2 : ℝ) • S x)⁻¹ *ᵥ (S x *ᵥ Bp x))) μ)
    (I : ℝ) (hI : I = -(1 / (4 * π)) * ∫ x, frob (Q x - vecMulVec (Bp x) (Bp x)) (S x) ∂μ) :
    I - (1 / (2 * π)) *
        ∫ x, (S x *ᵥ Bp x) ⬝ᵥ ((1 + (2 : ℝ) • S x)⁻¹ *ᵥ (S x *ᵥ Bp x)) ∂μ ≤
      (1 / (8 * π)) * ∫ x, ((Q x).trace - 2 * (Bp x ⬝ᵥ B x) + Bp x ⬝ᵥ Bp x) ∂μ :=
  thm3_weak_duality_proof μ Q S B Bp hQ hS hA hobj hfrob hpen I hI

/-- Theorem 3(2), Eq. (14), `sup 𝒥 ≥ E_LB^{(C₁,C₂)}(w)`: scaled witnesses `t w`
with `I₃ + 2tS ≻ 0` reach `E_LB^{(C₁,C₂)}(w)` (as a supremum; `𝓘(tw) = t 𝓘(w)`), where
`C₁ = √((2/π) ∫ |S B_pot|²)`, `C₂ = 2s`. -/
theorem thm3_J_ge_closedForm {α : Type*} [MeasurableSpace α] (μ : Measure α) (Bp : α → Vec3)
    (S : α → Mat3) (hS : ∀ x, (S x).IsSymm) (hSm : AEStronglyMeasurable S μ) (s : ℝ)
    (hs0 : 0 ≤ s) (hs : ∀ x v, |v ⬝ᵥ (S x *ᵥ v)| ≤ s * (v ⬝ᵥ v))
    (hSBp : MemLp (fun x => S x *ᵥ Bp x) 2 μ) (I ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, (∀ x, (1 + (2 : ℝ) • (t • S x)).PosDef) ∧
      Integrable (fun x => ((t • S x) *ᵥ Bp x) ⬝ᵥ
          ((1 + (2 : ℝ) • (t • S x))⁻¹ *ᵥ ((t • S x) *ᵥ Bp x))) μ ∧
      closedFormLB (Real.sqrt ((2 / π) * ∫ x, (S x *ᵥ Bp x) ⬝ᵥ (S x *ᵥ Bp x) ∂μ)) (2 * s) I - ε <
        t * I - (1 / (2 * π)) * ∫ x, ((t • S x) *ᵥ Bp x) ⬝ᵥ
          ((1 + (2 : ℝ) • (t • S x))⁻¹ *ᵥ ((t • S x) *ᵥ Bp x)) ∂μ :=
  thm3_J_ge_closedForm_proof μ Bp S hS hSm s hs0 hs hSBp I ε hε

/-! ## Corollary 3A -/

/-- Corollary 3A: `T_M(BBᵀ + R) = T_M(B) − P_eff(R)`. -/
theorem cor3A_split (B : Vec3) (R : Mat3) :
    liftedStress (vecMulVec B B + R) = maxwellStress B - effPressure R :=
  cor3A_split_proof B R

/-- Corollary 3A: for symmetric `R`, `P_eff(R) ⪰ 0` iff `λ_max(R) ≤ ½ Tr R`. -/
theorem cor3A_peff_psd (R : Mat3) (hR : R.IsSymm) :
    (effPressure R).PosSemidef ↔ ∀ v, v ⬝ᵥ (R *ᵥ v) ≤ (1 / 2) * R.trace * (v ⬝ᵥ v) :=
  cor3A_peff_psd_proof R hR

/-- Corollary 3A: the rank-1 anisotropic slack `R = e₁e₁ᵀ ⪰ 0` has `P_eff(R)` not PSD. -/
theorem cor3A_peff_rank1 :
    (vecMulVec ![1, 0, 0] ![1, 0, 0] : Mat3).PosSemidef ∧
      ¬ (effPressure (vecMulVec ![1, 0, 0] ![1, 0, 0])).PosSemidef :=
  cor3A_peff_rank1_proof

/-- Corollary 3A, Eq. (15): isotropic slack `R = 8π p_eff I₃` gives
`T_M(Q) = T_M(B) − p_eff I₃` and `(1/8π) Tr Q = |B|²/8π + 3 p_eff`. -/
theorem cor3A_isotropic (B : Vec3) (peff : ℝ) :
    liftedStress (vecMulVec B B + (8 * π * peff) • (1 : Mat3)) =
        maxwellStress B - peff • (1 : Mat3) ∧
      (1 / (8 * π)) * (vecMulVec B B + (8 * π * peff) • (1 : Mat3)).trace =
        (B ⬝ᵥ B) / (8 * π) + 3 * peff :=
  cor3A_isotropic_proof B peff

/-- Corollary 3A(1)(i): a zero-gravity MHS balance `∇·(T_M(B) − p I₃) = 0` with `p ≥ 0`
is force-free feasible for `Q = BBᵀ + 8π p I₃`. -/
theorem cor3A_1i (B : Vec3 → Vec3) (p : Vec3 → ℝ) (x : Vec3) (hp : 0 ≤ p x)
    (hbal : divMat (fun y => maxwellStress (B y) - p y • (1 : Mat3)) x = 0) :
    divMat (fun y => liftedStress (vecMulVec (B y) (B y) + (8 * π * p y) • (1 : Mat3))) x = 0 ∧
      (momentMatrix (vecMulVec (B x) (B x) + (8 * π * p x) • (1 : Mat3)) (B x)).PosSemidef :=
  cor3A_1i_proof B p x hp hbal

/-- Proof of Corollary 3A(1)(ii): `R_ε ⪰ 0` with eigenvalues `0, c, 2c`. -/
theorem cor3A_1ii_slack (Bx Bz b : ℝ) :
    (collapseSlack Bx Bz b).PosSemidef ∧
      (collapseSlack Bx Bz b).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|)) *
          (Polynomial.X - Polynomial.C (2 * (Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|))) :=
  cor3A_1ii_slack_proof Bx Bz b

/-- Proof of Corollary 3A(1)(ii): with `Q_ε = B_ε B_εᵀ + R_ε`,
`Q_xy = Q_yz = 0`, `T_{M,xz}(Q_ε) = T_{M,xz}(B_pol)`, the `xx` and `zz` shifts equal
`−(b² + c)/(8π)`, and the objective density is `b² + 3c`. -/
theorem cor3A_1ii_stress (Bx Bz b : ℝ) :
    let Q := vecMulVec ![Bx, b, Bz] ![Bx, b, Bz] + collapseSlack Bx Bz b
    Q 0 1 = 0 ∧ Q 1 2 = 0 ∧
      liftedStress Q 0 2 = maxwellStress ![Bx, 0, Bz] 0 2 ∧
      liftedStress Q 0 0 - maxwellStress ![Bx, 0, Bz] 0 0 =
        -(b ^ 2 + Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|) / (8 * π) ∧
      liftedStress Q 2 2 - maxwellStress ![Bx, 0, Bz] 2 2 =
        -(b ^ 2 + Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|) / (8 * π) ∧
      Q.trace - 2 * (![Bx, 0, Bz] ⬝ᵥ ![Bx, b, Bz]) + ![Bx, 0, Bz] ⬝ᵥ ![Bx, 0, Bz] =
        b ^ 2 + 3 * (Real.sqrt (Bx ^ 2 + Bz ^ 2) * |b|) :=
  cor3A_1ii_stress_proof Bx Bz b

/-- Corollary 3A(1)(ii): the boundary-layer objective
`(1/8π) ∫∫ (b_ε² + 3c_ε) dx dz` tends to `0` as `ε → 0⁺`, for bounded continuous data and a
cutoff `f` with `|f| ≤ 1` vanishing on `[1, ∞)`. -/
theorem cor3A_1ii_collapse (L H K : ℝ) (Bx Bz : ℝ × ℝ → ℝ) (By0 f : ℝ → ℝ)
    (hBx : Continuous Bx) (hBz : Continuous Bz) (hBy0 : Continuous By0) (hf : Continuous f)
    (hKx : ∀ q, |Bx q| ≤ K) (hKz : ∀ q, |Bz q| ≤ K) (hKy : ∀ x, |By0 x| ≤ K)
    (hf1 : ∀ s, |f s| ≤ 1) (hf0 : ∀ s, 1 ≤ s → f s = 0) :
    Tendsto (fun ε => (1 / (8 * π)) *
        ∫ q in Set.Icc 0 L ×ˢ Set.Icc 0 H,
          ((f (q.2 / ε) * By0 q.1) ^ 2 +
            3 * (Real.sqrt (Bx q ^ 2 + Bz q ^ 2) * |f (q.2 / ε) * By0 q.1|)))
      (𝓝[>] 0) (𝓝 0) :=
  cor3A_1ii_collapse_proof L H K Bx Bz By0 f hBx hBz hBy0 hf hKx hKz hKy hf1 hf0

/-- Corollary 3A(2): exact pinning `Q = BBᵀ` forces the slack `R = 0` (so `p_eff = 0`
for isotropic slack). -/
theorem cor3A_2_pinning (B : Vec3) (R : Mat3) (peff : ℝ)
    (hpin : vecMulVec B B + R = vecMulVec B B) (hiso : R = (8 * π * peff) • (1 : Mat3)) :
    R = 0 ∧ peff = 0 :=
  cor3A_2_pinning_proof B R peff hpin hiso

/-- Corollary 3A(2): averaging the traces `b ± a e` gives `Q = bbᵀ + a² eeᵀ` with zero
mean shift. -/
theorem cor3A_2_noisy (b e : Vec3) (a : ℝ) :
    (1 / 2 : ℝ) • (vecMulVec (b + a • e) (b + a • e) + vecMulVec (b - a • e) (b - a • e)) =
        vecMulVec b b + a ^ 2 • vecMulVec e e ∧
      (1 / 2 : ℝ) • ((b + a • e) + (b - a • e)) = b :=
  cor3A_2_noisy_proof b e a

/-! ## Theorem 4 -/

/-- Theorem 4(1), Eq. (16): the exact expansion of `ĝ` under noise `(ε_H, ε_z)`:
the two printed first-order terms plus the remainder `(ΔA/4π) Σⱼ (w_{H,j}·(ε_{H,j} − (G ε_z)ⱼ)) ε_{z,j}`,
which is `O(ε_H ε_z + ε_z²)`. -/
theorem thm4_expansion {ι : Type*} [Fintype ι] (dA : ℝ) (w : ι → Fin 2 → ℝ)
    (G : Fin 2 → Matrix ι ι ℝ) (BH eH : ι → Fin 2 → ℝ) (Bz ez : ι → ℝ) :
    gHat dA w G (BH + eH) (Bz + ez) - gHat dA w G BH Bz =
      dA / (4 * π) * ∑ j, ∑ k, (w j k * Bz j) * eH j k +
        dA / (4 * π) * ∑ j, ((∑ k, w j k * (BH j k - (G k *ᵥ Bz) j)) -
          ∑ k, ((G k)ᵀ *ᵥ (fun i => w i k * Bz i)) j) * ez j +
        dA / (4 * π) * ∑ j, (∑ k, w j k * (eH j k - (G k *ᵥ ez) j)) * ez j :=
  thm4_expansion_proof dA w G BH eH Bz ez

/-- Theorem 4(1)(i): `w_H = (−∂_y ψ, ∂_x ψ)` with `ψ = 0` on `∂Σ₀` has zero mean over
`Σ₀ = [x₀, x₁] × [y₀, y₁]`, so a uniform cross-covariance `c₀` contributes `c₀·∫ w_H = 0`. -/
theorem thm4_zero_mean (x0 x1 y0 y1 : ℝ) (hx : x0 ≤ x1) (hy : y0 ≤ y1) (ψ : ℝ × ℝ → ℝ)
    (hψ : ContDiff ℝ 1 ψ)
    (hbx : ∀ y ∈ Set.Icc y0 y1, ψ (x0, y) = 0 ∧ ψ (x1, y) = 0)
    (hby : ∀ x ∈ Set.Icc x0 x1, ψ (x, y0) = 0 ∧ ψ (x, y1) = 0) :
    (∫ x in x0..x1, ∫ y in y0..y1, fderiv ℝ ψ (x, y) (0, 1)) = 0 ∧
      (∫ x in x0..x1, ∫ y in y0..y1, fderiv ℝ ψ (x, y) (1, 0)) = 0 :=
  thm4_zero_mean_proof x0 x1 y0 y1 hx hy ψ hψ hbx hby

/-- Theorem 4(1)(ii): with projected per-pixel correlations `|ρⱼ| ≤ ρ`, the
cross-covariance term is at most `2ρ √(V_H V_z)`, and relative to `V_H + V_z` at most
`2ρ√q/(1 + q)`, `q = V_z/V_H`. -/
theorem thm4_cross_cov {ι : Type*} [Fintype ι] (a b σH σz ρj : ι → ℝ) (ρ : ℝ)
    (hρ : ∀ j, |ρj j| ≤ ρ) (hVH : 0 < ∑ j, (a j * σH j) ^ 2) :
    |2 * ∑ j, a j * ρj j * σH j * σz j * b j| / (∑ j, (a j * σH j) ^ 2 + ∑ j, (b j * σz j) ^ 2) ≤
      2 * ρ * Real.sqrt ((∑ j, (b j * σz j) ^ 2) / ∑ j, (a j * σH j) ^ 2) /
        (1 + (∑ j, (b j * σz j) ^ 2) / ∑ j, (a j * σH j) ^ 2) :=
  thm4_cross_cov_proof a b σH σz ρj ρ hρ hVH

/-- Theorem 4(2): from the chi-square tail bound of Laurent and Massart [LM00, Eq. (4.3)],
`P(U − r ≥ 2√(r x) + 2x) ≤ e^{−x}` for `U = X²` (hypothesis `hLM`), and `r ≤ K`, the threshold
`√K + z` has tail `P(X ≥ √K + z) ≤ e^{−z²/2}`. -/
theorem thm4_guard {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (r K : ℕ) (hrK : r ≤ K)
    (hLM : ∀ x : ℝ, 0 < x →
      P {ω | (r : ℝ) + 2 * Real.sqrt (r * x) + 2 * x ≤ X ω ^ 2} ≤ ENNReal.ofReal (Real.exp (-x)))
    (z : ℝ) (hz : 0 ≤ z) :
    P {ω | Real.sqrt K + z ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-z ^ 2 / 2)) :=
  thm4_guard_proof P X r K hrK hLM z hz

/-- Theorem 4(2) for Gaussian inputs, without the cited tail bound: if `X = √(Σᵢ Gᵢ²)` for `r`
independent standard Gaussian variables (the whitened noise of the linearized model) and `r ≤ K`, then
`P(X ≥ √K + z) ≤ e^{−z²/2}` for every `z ≥ 0`. -/
theorem thm4_guard_gaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (r K : ℕ) (hrK : r ≤ K) (G : Fin r → Ω → ℝ)
    (hG : ∀ i, Measurable (G i)) (hind : ProbabilityTheory.iIndepFun G P)
    (hgauss : ∀ i, P.map (G i) = ProbabilityTheory.gaussianReal 0 1) (z : ℝ) (hz : 0 ≤ z) :
    P {ω | Real.sqrt K + z ≤ Real.sqrt (∑ i, G i ω ^ 2)} ≤
      ENNReal.ofReal (Real.exp (-z ^ 2 / 2)) :=
  thm4_guard_gaussian_proof P r K hrK G hG hind hgauss z hz

/-- Theorem 4: the printed numbers `1.00258² − 1 ≈ 0.00516`, the aggregate
`≈ 12%` (`2·0.833·√q/(1+q)` at that `q`), `e^{−25/2} ≈ 3.7 × 10⁻⁶` and `√48 − 4 ≈ 2.93`. -/
theorem thm4_numerics :
    (0.00516 : ℝ) < 1.00258 ^ 2 - 1 ∧ (1.00258 : ℝ) ^ 2 - 1 < 0.00517 ∧
      (0.115 : ℝ) < 2 * 0.833 * Real.sqrt (1.00258 ^ 2 - 1) / (1 + (1.00258 ^ 2 - 1)) ∧
      2 * 0.833 * Real.sqrt (1.00258 ^ 2 - 1) / (1 + (1.00258 ^ 2 - 1)) < (0.125 : ℝ) ∧
      (3.65e-6 : ℝ) < Real.exp (-(5 : ℝ) ^ 2 / 2) ∧ Real.exp (-(5 : ℝ) ^ 2 / 2) < 3.75e-6 ∧
      (2.925 : ℝ) < Real.sqrt 48 - 4 ∧ Real.sqrt 48 - 4 < 2.935 :=
  thm4_numerics_proof

end SolarMHSVirial
