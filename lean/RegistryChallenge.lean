-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Definitions for "Horizontal Shear Breaks the Force-Free Barrier in Solar Coronal Free Energy"

Vectors of `ℝ³` are functions `Fin 3 → ℝ` with the components `0 = x`, `1 = y`, `2 = z`. Their Euclidean length is `eucl v = √(v
⬝ᵥ v)`. The norm of Mathlib on this type is the maximum norm. It is used only for topology, for the balls around a Lebesgue point,
for the distance to a set, and in Hölder and Lipschitz conditions, where it changes no more than the constants. Points of the
photosphere are functions `Fin 2 → ℝ`. Gaussian units: the energy density of a field is `|B|²/(8π)`.

An equilibrium in the cutout (`Cutout.IsEquilibrium`) always has finite magnetic energy in the box and a pressure that is integrable
there. The comments of the theorems do not repeat it.
-/
@[expose] public section
namespace SolarMHSVirial
open Matrix Real MeasureTheory Set Filter Topology
/-- A vector of `ℝ³`: components `0 = x`, `1 = y`, `2 = z`. -/
abbrev Vec3 := Fin 3 → ℝ
/-- A real `3 × 3` matrix. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
/-- The unit vertical vector `ẑ`. -/
def zhat : Vec3 := ![0, 0, 1]
/-- Maxwell stress tensor `T_M(B) = (1/4π)(B Bᵀ − ½|B|² I₃)` (Section 2). -/
noncomputable def maxwellStress (B : Vec3) : Mat3 :=
  (1 / (4 * π)) • (vecMulVec B B - ((1 / 2 : ℝ) * (B ⬝ᵥ B)) • (1 : Mat3))
/-- Lifted Maxwell stress `T_M(Q) = (1/4π)(Q − ½ Tr(Q) I₃)` of a matrix field value (Theorem 3). -/
noncomputable def liftedStress (Q : Mat3) : Mat3 := (1 / (4 * π)) • (Q - ((1 / 2 : ℝ) * Q.trace) • (1 : Mat3))
/-- Effective pressure tensor `P_eff(R) = (1/4π)(½ Tr(R) I₃ − R)` (Corollary 3A). -/
noncomputable def effPressure (R : Mat3) : Mat3 := (1 / (4 * π)) • (((1 / 2 : ℝ) * R.trace) • (1 : Mat3) - R)
/-- Frobenius contraction `A : S = Σᵢⱼ Aᵢⱼ Sᵢⱼ`. -/
def frob (A S : Mat3) : ℝ := ∑ i, ∑ j, A i j * S i j
/-- Partial derivative `∂ⱼ Fᵢ` at `x` of a field `F : ℝ³ → ℝ³`. -/
noncomputable def pd (F : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) : ℝ := fderiv ℝ F x (Pi.single j 1) i
/-- Divergence `∇·F = Σⱼ ∂ⱼ Fⱼ` at `x`. -/
noncomputable def div (F : Vec3 → Vec3) (x : Vec3) : ℝ := ∑ j, pd F x j j
/-- Curl `∇×F` at `x`. -/
noncomputable def curl (F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  ![pd F x 2 1 - pd F x 1 2, pd F x 0 2 - pd F x 2 0, pd F x 1 0 - pd F x 0 1]
/-- Row divergence `(∇·M)ᵢ = Σⱼ ∂ⱼ Mᵢⱼ` at `x` of a matrix field `M : ℝ³ → Mat3`. -/
noncomputable def divMat (M : Vec3 → Mat3) (x : Vec3) : Vec3 :=
  fun i => ∑ j, fderiv ℝ (fun y => M y i j) x (Pi.single j 1)
/-- Strain-rate tensor `S_w = ½(∇w + ∇wᵀ)` at `x`. -/
noncomputable def symJac (w : Vec3 → Vec3) (x : Vec3) : Mat3 := fun i j => (pd w x i j + pd w x j i) / 2
/-- The `4 × 4` augmented moment matrix `[[Q, B], [Bᵀ, 1]]` (Theorem 3). -/
def momentMatrix (Q : Mat3) (B : Vec3) : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  fromBlocks Q (replicateCol (Fin 1) B) (replicateRow (Fin 1) B) 1
/-- The `4 × 4` Schur block `[[A, q], [qᵀ, t]]` of the linear matrix inequality (11). -/
def schurBlock (A : Mat3) (q : Vec3) (t : ℝ) : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  fromBlocks A (replicateCol (Fin 1) q) (replicateRow (Fin 1) q) (fun _ _ => t)
/-- The closed-form quadratic lower bound of equation (8):
`((√(C₁² + 4 C₂ |I|) − C₁) / (2 C₂))²`. -/
noncomputable def closedFormLB (C1 C2 I : ℝ) : ℝ := ((Real.sqrt (C1 ^ 2 + 4 * C2 * |I|) - C1) / (2 * C2)) ^ 2
/-- The arcade bound of equation (9): `W²/(4 E_pot)` if `W ≤ 2 E_pot`, else `W − E_pot`. It is used for `E_pot > 0`. -/
noncomputable def arcadeLB (W Epot : ℝ) : ℝ := if W ≤ 2 * Epot then W ^ 2 / (4 * Epot) else W - Epot
/-- Spherical Bessel function `j₁(u) = sin u / u² − cos u / u`. -/
noncomputable def sj1 (u : ℝ) : ℝ := Real.sin u / u ^ 2 - Real.cos u / u
/-- Spherical Bessel function `j₂(u) = (3/u³ − 1/u) sin u − 3 cos u / u²`. -/
noncomputable def sj2 (u : ℝ) : ℝ := (3 / u ^ 3 - 1 / u) * Real.sin u - 3 * Real.cos u / u ^ 2
/-- The cavity profile of equation (6): `Φ(r) = (4π c₀ R⁴/u²)(r j₁(u r/R)/(R j₁(u)) − r²/R²)`. -/
noncomputable def cavityProfile (c0 R u : ℝ) (r : ℝ) : ℝ :=
  4 * π * c0 * R ^ 4 / u ^ 2 * (r * sj1 (u * r / R) / (R * sj1 u) - r ^ 2 / R ^ 2)
/-- Kernel `G_x(u₁, u₂; v₁, v₂; z)` of equation (5) in closed form. -/
noncomputable def Gx (u1 u2 v1 v2 z : ℝ) : ℝ := (1 / (2 * π)) *
    ((arsinh (v2 / Real.sqrt (u1 ^ 2 + z ^ 2)) - arsinh (v2 / Real.sqrt (u2 ^ 2 + z ^ 2))) -
      (arsinh (v1 / Real.sqrt (u1 ^ 2 + z ^ 2)) - arsinh (v1 / Real.sqrt (u2 ^ 2 + z ^ 2))))
/-- Kernel `G_y(u₁, u₂; v₁, v₂; z)` of equation (5) in closed form. -/
noncomputable def Gy (u1 u2 v1 v2 z : ℝ) : ℝ := (1 / (2 * π)) *
    ((arsinh (u2 / Real.sqrt (v1 ^ 2 + z ^ 2)) - arsinh (u2 / Real.sqrt (v2 ^ 2 + z ^ 2))) -
      (arsinh (u1 / Real.sqrt (v1 ^ 2 + z ^ 2)) - arsinh (u1 / Real.sqrt (v2 ^ 2 + z ^ 2))))
/-- The corner function `arctan(u v / (z √(u² + v² + z²)))` of `G_z`. -/
noncomputable def gzCorner (u v z : ℝ) : ℝ := Real.arctan (u * v / (z * Real.sqrt (u ^ 2 + v ^ 2 + z ^ 2)))
/-- Kernel `G_z(u₁, u₂; v₁, v₂; z)` of equation (5) in closed form (double difference of corners). -/
noncomputable def Gz (u1 u2 v1 v2 z : ℝ) : ℝ := (1 / (2 * π)) *
    ((gzCorner u2 v2 z - gzCorner u1 v2 z) - (gzCorner u2 v1 z - gzCorner u1 v1 z))
/-- The open box `(a, b) = Πᵢ (aᵢ, bᵢ)`. -/
def openBox (a b : Vec3) : Set Vec3 := Set.pi Set.univ fun i => Set.Ioo (a i) (b i)
/-- Energy `(1/8π) ∫ |F|² dμ` of a field `F` on a measure space. -/
noncomputable def energy {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : α → Vec3) : ℝ :=
  (1 / (8 * π)) * ∫ x, F x ⬝ᵥ F x ∂μ
/-- Euclidean length `|v| = √(v·v)` of a vector of `ℝ³`. -/
noncomputable def eucl (v : Vec3) : ℝ := Real.sqrt (v ⬝ᵥ v)
/-- The photospheric point `(s₀, s₁, 0)` of `Γ₀ = {z = 0}`. -/
def photo (s : Fin 2 → ℝ) : Vec3 := ![s 0, s 1, 0]
/-- The potential field at `r` of the photospheric vertical field `B_z` restricted to a set
`U ⊆ Γ₀`: equation (3) with the integral over `U`,
`(1/2π) ∫_U B_z(r') (r − r')/|r − r'|³ dS'`. With `U = Σ₀` it is `B_pot^{Σ₀}`; with
`U = Γ₀ \ Σ₀` it is `B_ext`. -/
noncomputable def potFieldOn (U : Set (Fin 2 → ℝ)) (Bz : (Fin 2 → ℝ) → ℝ) (r : Vec3) : Vec3 :=
  (1 / (2 * π)) • ∫ s in U, (Bz s / eucl (r - photo s) ^ 3) • (r - photo s)
/-- The horizontal test field `w = (−∂_y ψ, ∂_x ψ, 0)` of a stream function `ψ` (Section 3.2). -/
noncomputable def testField (ψ : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  ![-(fderiv ℝ ψ x (Pi.single 1 1)), fderiv ℝ ψ x (Pi.single 0 1), 0]
/-- The boundary functional of Theorem 4 for one test field on a finite set `ι` of pixels with the area `ΔA`: `ĝ = (ΔA/4π) Σⱼ
(w_{H,j} · (B_{H,j} − (G_H B_z)ⱼ)) B_{z,j}`. The matrix `G k` stands for the linear operator that gives the horizontal component
`k` of the potential field (Lemma 0); here it is any matrix. -/
noncomputable def gHat {ι : Type*} [Fintype ι] (dA : ℝ) (w : ι → Fin 2 → ℝ)
    (G : Fin 2 → Matrix ι ι ℝ) (BH : ι → Fin 2 → ℝ) (Bz : ι → ℝ) : ℝ :=
  dA / (4 * π) * ∑ j, (∑ k, w j k * (BH j k - (G k *ᵥ Bz) j)) * Bz j

/-! ## Weak equations -/
/-- The open half-space `z > 0`. -/
def corona : Set Vec3 := {r | 0 < r 2}
/-- `∇·M = f` in the open set `Ω`, in the weak sense. -/
def WeakDiv (Ω : Set Vec3) (M : Vec3 → Mat3) (f : Vec3 → Vec3) : Prop :=
  ∀ φ : Vec3 → Vec3, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ r in Ω, frob (M r) (fun i j => pd φ r i j) = -∫ r in Ω, f r ⬝ᵥ φ r
/-- `∇·B = 0` in the open set `Ω`, in the weak sense, for a field `B` that is locally integrable in `Ω`. Wherever it is used, the
other conditions on the field give the local integrability, or it is asked for. -/
def WeakDivFree (Ω : Set Vec3) (B : Vec3 → Vec3) : Prop :=
  ∀ φ : Vec3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ r in Ω, ∑ j, B r j * fderiv ℝ φ r (Pi.single j 1) = 0
/-- Balance of forces `∇·(T - p I₃) = ρ g(z) ẑ` in `Ω`, in the weak sense, for a stress tensor `T`, a pressure `p`, a density
`ρ` and a gravity `g`. -/
structure IsBalanced (Ω : Set Vec3) (g : ℝ → ℝ) (T : Vec3 → Mat3) (p ρ : Vec3 → ℝ) : Prop where
  stress : ∀ i j, LocallyIntegrableOn (fun r => T r i j) Ω
  pressure : LocallyIntegrableOn p Ω
  weight : LocallyIntegrableOn (fun r => ρ r * g (r 2)) Ω
  balance : WeakDiv Ω (fun r => T r - p r • (1 : Mat3)) fun r => (ρ r * g (r 2)) • zhat
/-- Magnetohydrostatic equilibrium in `Ω`, equation (1). -/
structure IsMHS (Ω : Set Vec3) (g : ℝ → ℝ) (B : Vec3 → Vec3) (p ρ : Vec3 → ℝ) : Prop where
  measurable : AEStronglyMeasurable B (volume.restrict Ω)
  divFree : WeakDivFree Ω B
  balanced : IsBalanced Ω g (fun r => maxwellStress (B r)) p ρ

/-! ## Boundary values on the photosphere -/
/-- The point over the photospheric point `s` at height `z`. -/
def lift (s : Fin 2 → ℝ) (z : ℝ) : Vec3 := ![s 0, s 1, z]
/-- `z → 0⁺` along almost all heights. -/
noncomputable def toPhotosphere : Filter ℝ := 𝓝[>] 0 ⊓ ae volume
/-- The field `F` has the boundary values `F₀` on the part `S` of the photosphere: `∫_S |F(·, z) - F₀|²` tends to zero. It is
meant for fields that are measurable above `S`, as in all theorems about equilibria. -/
def HasTrace (S : Set (Fin 2 → ℝ)) (F : Vec3 → Vec3) (F₀ : (Fin 2 → ℝ) → Vec3) : Prop :=
  AEStronglyMeasurable F₀ (volume.restrict S) ∧
    Tendsto (fun z => ∫⁻ s in S, ENNReal.ofReal (eucl (F (lift s z) - F₀ s) ^ 2)) toPhotosphere (𝓝 0)
/-- The matrix field `Q` has the boundary values `Q₀` on the part `S` of the photosphere: `∫_S |Q(·, z) - Q₀|` tends to zero. It
is meant for fields that are measurable above `S`. -/
def HasStressTrace (S : Set (Fin 2 → ℝ)) (Q : Vec3 → Mat3) (Q₀ : (Fin 2 → ℝ) → Mat3) : Prop :=
  ∀ i j, AEStronglyMeasurable (fun s => Q₀ s i j) (volume.restrict S) ∧
    Tendsto (fun z => ∫⁻ s in S, ENNReal.ofReal |Q (lift s z) i j - Q₀ s i j|) toPhotosphere (𝓝 0)

/-! ## The half-space and the cavity of Theorem 1 -/
/-- An equilibrium in the half-space with finite energy, whose field and pressure are continuous in the open half-space, whose
pressure is positive, and whose field has the photospheric values `B₀`. -/
structure IsCoronalEquilibrium (g : ℝ → ℝ) (B : Vec3 → Vec3) (p ρ : Vec3 → ℝ) (B₀ : (Fin 2 → ℝ) → Vec3) : Prop where
  mhs : IsMHS corona g B p ρ
  finite_energy : IntegrableOn (fun r => B r ⬝ᵥ B r) corona
  field_continuous : ContinuousOn B corona
  pressure_continuous : ContinuousOn p corona
  pressure_pos : ∀ r ∈ corona, 0 < p r
  trace : ∀ S, IsCompact S → HasTrace S B B₀
/-- The potential field `B_pot` in the half-space, equation (3), for the vertical component of the photospheric values `B₀`. -/
noncomputable def potField (B₀ : (Fin 2 → ℝ) → Vec3) : Vec3 → Vec3 := potFieldOn univ fun s => B₀ s 2
/-- The free energy `E_free = (1/8π) ∫ |B - B_pot|²` over the half-space, for a field `B` with the photospheric values `B₀`. -/
noncomputable def freeEnergy (B : Vec3 → Vec3) (B₀ : (Fin 2 → ℝ) → Vec3) : ℝ :=
  energy (volume.restrict corona) fun r => B r - potField B₀ r
/-- The free energy is defined: the field `B` is measurable, the integral (3) converges, and `B - B_pot` has finite energy. -/
structure HasFreeEnergy (B : Vec3 → Vec3) (B₀ : (Fin 2 → ℝ) → Vec3) : Prop where
  measurable : AEStronglyMeasurable B (volume.restrict corona)
  flux : Integrable fun s : Fin 2 → ℝ => B₀ s 2 / (1 + s ⬝ᵥ s)
  finite : IntegrableOn (fun r => (B r - potField B₀ r) ⬝ᵥ (B r - potField B₀ r)) corona
/-- The pixel with centre `(x, y)` and sides `Δx`, `Δy`. -/
def pixel (x y Δx Δy : ℝ) : Set (Fin 2 → ℝ) := Icc ![x - Δx / 2, y - Δy / 2] ![x + Δx / 2, y + Δy / 2]
/-- `u₁`, the first positive root of `j₂`. -/
noncomputable def firstRoot : ℝ := sInf {u | 0 < u ∧ sj2 u = 0}
/-- The vector `Ψ/(r sin θ) e_φ` of the cavity, for the flux function `Ψ = Φ(r) sin²θ` with the profile `Φ` of equation (6), in
Cartesian coordinates `y` around the centre: `(Φ(|y|)/|y|²) (-y₁, y₀, 0)` for `|y| < R`, and `0` outside. -/
noncomputable def cavityVector (c₀ R : ℝ) (y : Vec3) : Vec3 :=
  if eucl y < R then (cavityProfile c₀ R firstRoot (eucl y) / (y ⬝ᵥ y)) • ![-y 1, y 0, 0] else 0
/-- The field of the cavity, `δB = ∇Ψ × e_φ/(r sin θ) + α Ψ/(r sin θ) e_φ` with `α = u₁/R`. The first term is the curl of
`Ψ/(r sin θ) e_φ`. -/
noncomputable def cavityField (c₀ R : ℝ) (y : Vec3) : Vec3 :=
  curl (cavityVector c₀ R) y + (firstRoot / R) • cavityVector c₀ R y
/-- The pressure of the cavity, `δp = c₀ Ψ = c₀ Φ(r) sin²θ`, and `0` outside. -/
noncomputable def cavityPressure (c₀ R : ℝ) (y : Vec3) : ℝ :=
  if eucl y < R then c₀ * (cavityProfile c₀ R firstRoot (eucl y) * ((y 0 ^ 2 + y 1 ^ 2) / (y ⬝ᵥ y))) else 0

/-! ## Cutouts -/
/-- A cutout: the rectangle `Σ₀ = [lo 0, hi 0] × [lo 1, hi 1]` on the photosphere and the open box `Ω_B` of height `H` above it.
-/
structure Cutout where
  lo : Fin 2 → ℝ
  hi : Fin 2 → ℝ
  H : ℝ
  lo_lt_hi : ∀ i, lo i < hi i
  H_pos : 0 < H
namespace Cutout
variable (C : Cutout)
/-- The rectangle `Σ₀`. -/
def base : Set (Fin 2 → ℝ) := Icc C.lo C.hi
/-- The open box `Ω_B`. -/
def box : Set Vec3 := openBox ![C.lo 0, C.lo 1, 0] ![C.hi 0, C.hi 1, C.H]
/-- The closed box. -/
def closedBox : Set Vec3 := Icc ![C.lo 0, C.lo 1, 0] ![C.hi 0, C.hi 1, C.H]
/-- The edge `∂Σ₀ × {0}`. -/
def edge : Set Vec3 := photo '' frontier C.base
/-- The potential field `B_pot^{Σ₀}` of the cutout, for the vertical component of the observed field `Bobs` on `Σ₀`. -/
noncomputable def pot (Bobs : (Fin 2 → ℝ) → Vec3) : Vec3 → Vec3 := potFieldOn C.base fun s => Bobs s 2
/-- The boundary values of `B_pot^{Σ₀}` on `Σ₀`. For a square-integrable vertical component they exist, by `cutout_trace`, and are
unique almost everywhere. -/
noncomputable def potTrace (Bobs : (Fin 2 → ℝ) → Vec3) : (Fin 2 → ℝ) → Vec3 :=
  Classical.epsilon fun F₀ => HasTrace C.base (C.pot Bobs) F₀
/-- An equilibrium with finite energy in the box, whose pressure is integrable and whose field has the observed boundary
values `Bobs` on `Σ₀`. -/
structure IsEquilibrium (g : ℝ → ℝ) (B : Vec3 → Vec3) (p ρ : Vec3 → ℝ) (Bobs : (Fin 2 → ℝ) → Vec3) : Prop where
  mhs : IsMHS C.box g B p ρ
  finite_energy : IntegrableOn (fun r => B r ⬝ᵥ B r) C.box
  pressure : IntegrableOn p C.box
  trace : HasTrace C.base B Bobs
/-- The energy `Ẽ_free(Ω_B) = (1/8π) ∫ |B - B_pot^{Σ₀}|²` over the box. -/
noncomputable def freeEnergy (B : Vec3 → Vec3) (Bobs : (Fin 2 → ℝ) → Vec3) : ℝ :=
  energy (volume.restrict C.box) fun r => B r - C.pot Bobs r
/-- The stream functions `ψ` of the test fields `𝒲(Ω_B)`: twice continuously differentiable, with `ψ = 0` and `∇ψ = 0` on
`∂Ω_B ∖ Σ₀`. The test field is `w = (-∂_y ψ, ∂_x ψ, 0)`. -/
structure IsTest (ψ : Vec3 → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 ψ
  wall : ∀ r ∈ C.closedBox, r ∉ C.box → r 2 ≠ 0 → ψ r = 0 ∧ fderiv ℝ ψ r = 0
/-- The boundary functional `𝓘(w) = (1/4π) ∫_{Σ₀} (w_H · b̃_H) B_z`, equation (7), with `b̃ = B - B_pot^{Σ₀}`. The third component
of `w` is zero. -/
noncomputable def shear (Bobs : (Fin 2 → ℝ) → Vec3) (ψ : Vec3 → ℝ) : ℝ :=
  1 / (4 * π) * ∫ s in C.base, (testField ψ (photo s) ⬝ᵥ (Bobs s - C.potTrace Bobs s)) * Bobs s 2
end Cutout
/-- The strain `S_w` of the test field with the stream function `ψ`. -/
noncomputable def strain (ψ : Vec3 → ℝ) (r : Vec3) : Mat3 := symJac (testField ψ) r
/-- The operator norm of a matrix for the Euclidean length. -/
noncomputable def opNorm (S : Mat3) : ℝ := sSup {x | ∃ v, eucl v ≤ 1 ∧ x = eucl (S *ᵥ v)}
namespace Cutout
variable (C : Cutout)
/-- `‖S_w‖`, the supremum of the operator norm over the box. -/
noncomputable def strainNorm (ψ : Vec3 → ℝ) : ℝ := sSup ((fun r => opNorm (strain ψ r)) '' C.box)
/-- `C₁(w) = √((2/π) ∫ |S_w B_pot|²)`. -/
noncomputable def C₁ (Bobs : (Fin 2 → ℝ) → Vec3) (ψ : Vec3 → ℝ) : ℝ :=
  √(2 / π * ∫ r in C.box, (strain ψ r *ᵥ C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ C.pot Bobs r))
/-- `C₂(w) = 2 ‖S_w‖`. -/
noncomputable def C₂ (ψ : Vec3 → ℝ) : ℝ := 2 * C.strainNorm ψ
/-- The bound `E_LB^{(C₁, C₂)}(w)` of equation (8). For `C₂ = 0` it is set to `0`, as in the paper. -/
noncomputable def quadraticBound (Bobs : (Fin 2 → ℝ) → Vec3) (ψ : Vec3 → ℝ) : ℝ :=
  if C.C₂ ψ = 0 then 0 else closedFormLB (C.C₁ Bobs ψ) (C.C₂ ψ) (C.shear Bobs ψ)
/-- The feasible set `𝒞_Schur` of Theorem 2B: `ψ` is the stream function of a test field, and `I₃ + 2 S_w` is positive definite on
the closed box. -/
def IsSchur (ψ : Vec3 → ℝ) : Prop := C.IsTest ψ ∧ ∀ r ∈ C.closedBox, (1 + (2 : ℝ) • strain ψ r).PosDef
/-- The integrand `(S B_pot)ᵀ (I₃ + 2 S)⁻¹ (S B_pot)` of equation (10). -/
noncomputable def schurDensity (Bobs : (Fin 2 → ℝ) → Vec3) (ψ : Vec3 → ℝ) (r : Vec3) : ℝ :=
  (strain ψ r *ᵥ C.pot Bobs r) ⬝ᵥ ((1 + (2 : ℝ) • strain ψ r)⁻¹ *ᵥ (strain ψ r *ᵥ C.pot Bobs r))
/-- The functional `𝒥(w)` of equation (10). -/
noncomputable def schurBound (Bobs : (Fin 2 → ℝ) → Vec3) (ψ : Vec3 → ℝ) : ℝ :=
  C.shear Bobs ψ - 1 / (2 * π) * ∫ r in C.box, C.schurDensity Bobs ψ r
end Cutout
/-- Theorem 2B, equation (11): `ψ` belongs to `𝒞_Schur`, `t ≥ 0` is integrable, and the `4 × 4` block matrix is positive
semidefinite in the open box. -/
structure Cutout.IsLMI (C : Cutout) (Bobs : (Fin 2 → ℝ) → Vec3) (ψ t : Vec3 → ℝ) : Prop where
  schur : C.IsSchur ψ
  integrable : IntegrableOn t C.box
  nonneg : ∀ r ∈ C.box, 0 ≤ t r
  block : ∀ r ∈ C.box, (schurBlock (1 + (2 : ℝ) • strain ψ r) (strain ψ r *ᵥ C.pot Bobs r) (t r)).PosSemidef
/-- The objective of (11). -/
noncomputable def Cutout.lmiValue (C : Cutout) (Bobs : (Fin 2 → ℝ) → Vec3) (ψ t : Vec3 → ℝ) : ℝ :=
  C.shear Bobs ψ - 1 / (2 * π) * ∫ r in C.box, t r
/-- A steady flow in the cutout, equation (2), with density `ρ ≥ 0`, finite magnetic and kinetic energy, a locally integrable mass
flux `ρ v` and an integrable pressure. The field has the observed boundary values, and no horizontal momentum flows through `Σ₀`:
`ρ v_z v_H = 0` there. -/
structure Cutout.IsFlow (C : Cutout) (g : ℝ → ℝ) (B v : Vec3 → Vec3) (p ρ : Vec3 → ℝ) (Bobs : (Fin 2 → ℝ) → Vec3) :
    Prop where
  measurable : AEStronglyMeasurable B (volume.restrict C.box) ∧ AEStronglyMeasurable v (volume.restrict C.box) ∧
    AEStronglyMeasurable ρ (volume.restrict C.box)
  divFree : WeakDivFree C.box B
  mass_integrable : LocallyIntegrableOn (fun r => ρ r • v r) C.box
  mass : WeakDivFree C.box fun r => ρ r • v r
  balanced : IsBalanced C.box g (fun r => maxwellStress (B r) - ρ r • vecMulVec (v r) (v r)) p ρ
  density_nonneg : ∀ r ∈ C.box, 0 ≤ ρ r
  finite_energy : IntegrableOn (fun r => B r ⬝ᵥ B r) C.box
  finite_kinetic : IntegrableOn (fun r => ρ r * (v r ⬝ᵥ v r)) C.box
  pressure : IntegrableOn p C.box
  trace : HasTrace C.base B Bobs
  no_flux : ∀ i : Fin 3, i ≠ 2 →
    Tendsto (fun z => ∫⁻ s in C.base, ENNReal.ofReal |ρ (lift s z) * v (lift s z) i * v (lift s z) 2|) toPhotosphere (𝓝 0)
/-- The kinetic energy `½ ∫ ρ |v|²` in the box. -/
noncomputable def Cutout.kineticEnergy (C : Cutout) (v : Vec3 → Vec3) (ρ : Vec3 → ℝ) : ℝ :=
  1 / 2 * ∫ r in C.box, ρ r * (v r ⬝ᵥ v r)

/-! ## The relaxation of Theorem 3 -/
/-- A point `(B, Q, p, ρ)` of the relaxation (13). -/
structure ShorPoint where
  B : Vec3 → Vec3
  Q : Vec3 → Mat3
  p : Vec3 → ℝ
  ρ : Vec3 → ℝ
/-- A field with its pressure and density as a point of the relaxation, `Q = B Bᵀ`. -/
def physicalPoint (B : Vec3 → Vec3) (p ρ : Vec3 → ℝ) : ShorPoint := ⟨B, fun r => vecMulVec (B r) (B r), p, ρ⟩
/-- The constraints of (13). In `Ω` the `4 × 4` moment matrix is positive semidefinite almost everywhere, and `∇·B = 0` and
`∇·(T_M(Q) - p I₃) = ρ g ẑ` hold in the weak sense. The entries of `Q` and the pressure are integrable over the cell `D`. On the
part `S` of the photosphere `B` and `Q` have boundary values that satisfy the condition `U` almost everywhere. -/
structure ShorPoint.IsFeasible (x : ShorPoint) (Ω D : Set Vec3) (S : Set (Fin 2 → ℝ)) (g : ℝ → ℝ)
    (U : (Fin 2 → ℝ) → Vec3 → Mat3 → Prop) : Prop where
  measurable : AEStronglyMeasurable x.B (volume.restrict Ω)
  integrable : ∀ i j, IntegrableOn (fun r => x.Q r i j) D
  pressure : IntegrableOn x.p D
  moment : ∀ᵐ r ∂volume.restrict Ω, (momentMatrix (x.Q r) (x.B r)).PosSemidef
  divFree : WeakDivFree Ω x.B
  balanced : IsBalanced Ω g (fun r => liftedStress (x.Q r)) x.p x.ρ
  boundary : ∃ B₀ Q₀, HasTrace S x.B B₀ ∧ HasStressTrace S x.Q Q₀ ∧ ∀ᵐ s ∂volume.restrict S, U s (B₀ s) (Q₀ s)
/-- The objective of (13) with the reference field `P`: `(1/8π) ∫_D (Tr Q - 2 P·B + |P|²)`. -/
noncomputable def ShorPoint.objective (x : ShorPoint) (D : Set Vec3) (P : Vec3 → Vec3) : ℝ :=
  1 / (8 * π) * ∫ r in D, ((x.Q r).trace - 2 * (P r ⬝ᵥ x.B r) + P r ⬝ᵥ P r)
/-- The class `𝒦_FF`: no pressure and no density. -/
def forceFreeClass (Ω : Set Vec3) : Set ShorPoint := {x | ∀ r ∈ Ω, x.p r = 0 ∧ x.ρ r = 0}
/-- The class `𝒦_MHS⁺`: pressure and density lie almost everywhere between `0` and bounds that depend on the height. -/
def boundedClass (Ω : Set Vec3) (pmax ρmax : ℝ → ℝ) : Set ShorPoint :=
  {x | ∀ᵐ r ∂volume.restrict Ω, 0 ≤ x.p r ∧ x.p r ≤ pmax (r 2) ∧ 0 ≤ x.ρ r ∧ x.ρ r ≤ ρmax (r 2)}
/-- The value of (13) over the feasible points of a class `K`, as an extended real number: `∞` if there is no such point. For
the set of all points, `univ`, nothing more is asked of pressure and density than the constraints. So its value is at most the
value of the class `𝒦_MHS^free` of the paper, which has the pressure in `H¹` and the density in `L²`. -/
noncomputable def shorValue (Ω D : Set Vec3) (S : Set (Fin 2 → ℝ)) (g : ℝ → ℝ) (U : (Fin 2 → ℝ) → Vec3 → Mat3 → Prop)
    (K : Set ShorPoint) (P : Vec3 → Vec3) : EReal :=
  sInf {e | ∃ x : ShorPoint, x.IsFeasible Ω D S g U ∧ x ∈ K ∧ e = ((x.objective D P : ℝ) : EReal)}
/-- The boundary condition `𝒰_τ(B_obs)`: `(b, q)` is in the convex hull of the pairs `(b', b' b'ᵀ)` with
`(b' - B_obs)ᵀ Σ_obs⁻¹ (b' - B_obs) ≤ τ²`. The covariance `Σ_obs` of a pixel is positive definite in every theorem that uses it; then
`τ = 0` gives
`b = B_obs` and `q = B_obs B_obsᵀ`. -/
def noisyBoundary (Bobs : (Fin 2 → ℝ) → Vec3) (Cov : (Fin 2 → ℝ) → Mat3) (τ : ℝ) (s : Fin 2 → ℝ) (b : Vec3) (q : Mat3) :
    Prop :=
  (b, q) ∈ convexHull ℝ {x : Vec3 × Mat3 | ∃ b' : Vec3,
    (b' - Bobs s) ⬝ᵥ ((Cov s)⁻¹ *ᵥ (b' - Bobs s)) ≤ τ ^ 2 ∧ x = (b', vecMulVec b' b')}
/-- The unpinned boundary condition of Corollary 3A: `b = B_obs`, and `q - B_obs B_obsᵀ` is positive semidefinite. -/
def unpinnedBoundary (Bobs : (Fin 2 → ℝ) → Vec3) (s : Fin 2 → ℝ) (b : Vec3) (q : Mat3) : Prop :=
  b = Bobs s ∧ (q - vecMulVec (Bobs s) (Bobs s)).PosSemidef
/-- `E_LB^Shor(Ω_B)` for the cutout, with the boundary condition `𝒰_τ` and the class `K`. -/
noncomputable def Cutout.shorBound (C : Cutout) (g : ℝ → ℝ) (Bobs : (Fin 2 → ℝ) → Vec3) (Cov : (Fin 2 → ℝ) → Mat3) (τ : ℝ)
    (K : Set ShorPoint) : EReal :=
  shorValue C.box C.box C.base g (noisyBoundary Bobs Cov τ) K (C.pot Bobs)

/-! ## Periodic arcades -/
/-- The layer `0 < z < H`. -/
def slab (H : ℝ) : Set Vec3 := {r | 0 < r 2 ∧ r 2 < H}
/-- The cell of the arcade: one period `L` along `x`, unit length along `y`. -/
def arcadeCell (L H : ℝ) : Set Vec3 := openBox ![0, 0, 0] ![L, 1, H]
/-- The base of the cell. -/
def arcadeBase (L : ℝ) : Set (Fin 2 → ℝ) := Icc ![0, 0] ![L, 1]
/-- The function has the period `L` along `x` and does not depend on `y`. -/
def IsArcadeFun {α : Type*} (L : ℝ) (F : Vec3 → α) : Prop :=
  ∀ r : Vec3, F ![r 0 + L, r 1, r 2] = F r ∧ ∀ y, F ![r 0, y, r 2] = F r
/-- The points of the relaxation for an arcade: periodic along `x` and independent of `y`. -/
def arcadeClass (L : ℝ) : Set ShorPoint :=
  {x | IsArcadeFun L x.B ∧ IsArcadeFun L x.Q ∧ IsArcadeFun L x.p ∧ IsArcadeFun L x.ρ}
/-- A poloidal potential field of an arcade: periodic along `x`, without a component along `y`, free of curl and divergence above
the photosphere, and continuous up to it. The potential field that decays with the height is one of them. -/
structure IsPotentialArcade (L : ℝ) (P : Vec3 → Vec3) : Prop where
  symm : IsArcadeFun L P
  poloidal : ∀ r, P r 1 = 0
  continuousOn : ContinuousOn P {r | 0 ≤ r 2}
  contDiffOn : ContDiffOn ℝ 1 P corona
  divFree : ∀ r ∈ corona, div P r = 0
  curlFree : ∀ r ∈ corona, curl P r = 0
/-- The half-plane `z > 0`, with points `(x, z)`. -/
def halfPlane : Set (ℝ × ℝ) := {q | 0 < q.2}
/-- A function of `(x, z)` as a function on the half-space that does not depend on `y`. -/
def extrude {α : Type*} (F : ℝ × ℝ → α) (r : Vec3) : α := F (r 0, r 2)
/-- An equilibrium that does not depend on `y`, with finite energy on the half-plane, boundary values `b₀(x)` in the sense of
`L²(ℝ)`, and no net torque `∫ B_y B_z dx = 0` on the photosphere. -/
structure IsArcade (g : ℝ → ℝ) (b : ℝ × ℝ → Vec3) (p ρ : ℝ × ℝ → ℝ) (b₀ : ℝ → Vec3) : Prop where
  mhs : IsMHS corona g (extrude b) (extrude p) (extrude ρ)
  measurable : AEStronglyMeasurable b (volume.restrict halfPlane)
  finite_energy : IntegrableOn (fun q => b q ⬝ᵥ b q) halfPlane
  trace_measurable : AEStronglyMeasurable b₀ volume
  trace : Tendsto (fun z => ∫⁻ x, ENNReal.ofReal (eucl (b (x, z) - b₀ x) ^ 2)) toPhotosphere (𝓝 0)
  no_torque : ∫ x, b₀ x 1 * b₀ x 2 = 0
/-- The potential field of the arcade: `P = -(∂_x χ, 0, ∂_z χ)` with finite energy, free of divergence, and with the vertical
component of `b₀` on the photosphere. -/
structure IsArcadePotential (P : ℝ × ℝ → Vec3) (b₀ : ℝ → Vec3) : Prop where
  gradient : ∃ χ : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 χ halfPlane ∧
    ∀ q ∈ halfPlane, P q = -![fderiv ℝ χ q (1, 0), 0, fderiv ℝ χ q (0, 1)]
  divFree : WeakDivFree corona (extrude P)
  finite_energy : IntegrableOn (fun q => P q ⬝ᵥ P q) halfPlane
  trace : Tendsto (fun z => ∫⁻ x, ENNReal.ofReal ((P (x, z) 2 - b₀ x 2) ^ 2)) toPhotosphere (𝓝 0)
/-- The distance `W₁` of two measures on the line: the infimum of `∫ |x - y| dm` over the measures `m` on the plane with these
marginals. -/
noncomputable def wasserstein (μ ν : Measure ℝ) : ENNReal :=
  ⨅ (m : Measure (ℝ × ℝ)) (_ : m.map Prod.fst = μ ∧ m.map Prod.snd = ν), ∫⁻ q, ENNReal.ofReal |q.1 - q.2| ∂m
/-- `W_sh = (1/4π) W₁((B_y B_z)⁺, (B_y B_z)⁻)` on the photosphere. -/
noncomputable def shearDistance (b₀ : ℝ → Vec3) : ENNReal :=
  ENNReal.ofReal (1 / (4 * π)) * wasserstein (volume.withDensity fun x => ENNReal.ofReal (b₀ x 1 * b₀ x 2))
    (volume.withDensity fun x => ENNReal.ofReal (-(b₀ x 1 * b₀ x 2)))
/-- For `k > 0` and `|α| < k` this is the linear force-free arcade with the wave number `k`: `e^{-ℓz} (-(ℓ/k) cos kx, -(α/k) cos
kx, sin kx)` with `ℓ = √(k² - α²)`. -/
noncomputable def linearArcade (k α : ℝ) (q : ℝ × ℝ) : Vec3 :=
  rexp (-(√(k ^ 2 - α ^ 2) * q.2)) • ![-(√(k ^ 2 - α ^ 2) / k * cos (k * q.1)), -(α / k * cos (k * q.1)), sin (k * q.1)]
/-- Energy of one period `0 ≤ x ≤ 2π/k`, per unit length. -/
noncomputable def periodEnergy (k : ℝ) (F : ℝ × ℝ → Vec3) : ℝ := energy (volume.restrict (Icc 0 (2 * π / k) ×ˢ Ioi 0)) F
/-- The shear distance of one period: the supremum of `(1/4π) ∫ B_y B_z v dx` over the functions `v` with the period `2π/k` and the
Lipschitz constant `1`. -/
noncomputable def periodShear (k α : ℝ) : ℝ :=
  sSup {e | ∃ v : ℝ → ℝ, LipschitzWith 1 v ∧ (∀ x, v (x + 2 * π / k) = v x) ∧
    e = 1 / (4 * π) * ∫ x in (0 : ℝ)..2 * π / k, linearArcade k α (x, 0) 1 * linearArcade k α (x, 0) 2 * v x}
/-- Energy per unit length of a field on the half-plane. -/
noncomputable def arcadeEnergy (F : ℝ × ℝ → Vec3) : ℝ := energy (volume.restrict halfPlane) F
section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- The matrix `J_H` of equation (16): the derivative of the values `ĝ_k` by the horizontal field in the pixels. `ΔA` is the area
of a pixel, `w k` the horizontal test field `k` on the pixels, `B_z` the vertical field. -/
noncomputable def noiseJH (dA : ℝ) (w : κ → ι → Fin 2 → ℝ) (Bz : ι → ℝ) : Matrix κ (ι × Fin 2) ℝ :=
  fun k a => dA / (4 * π) * (w k a.1 a.2 * Bz a.1)
/-- The matrix `J_z` of equation (16): the derivative of the values `ĝ_k` by the vertical field in the pixels. `G` is the linear
operator that gives the horizontal potential field, and `b̃_H = B_H - G B_z`. -/
noncomputable def noiseJz (dA : ℝ) (w : κ → ι → Fin 2 → ℝ) (G : Fin 2 → Matrix ι ι ℝ) (BH : ι → Fin 2 → ℝ) (Bz : ι → ℝ) :
    Matrix κ ι ℝ :=
  fun k j => dA / (4 * π) * ((∑ c, w k j c * (BH j c - (G c *ᵥ Bz) j)) - ∑ c, ((G c)ᵀ *ᵥ fun i => w k i c * Bz i) j)
variable [DecidableEq ι] [DecidableEq κ]
/-- The covariance `Σ_g = J_H diag(σ_H²) J_Hᵀ + J_z diag(σ_z²) J_zᵀ`. -/
noncomputable def noiseCov (JH : Matrix κ (ι × Fin 2) ℝ) (Jz : Matrix κ ι ℝ) (σH : ι × Fin 2 → ℝ) (σz : ι → ℝ) :
    Matrix κ κ ℝ :=
  JH * diagonal (fun a => σH a ^ 2) * JHᵀ + Jz * diagonal (fun j => σz j ^ 2) * Jzᵀ
/-- The whitened statistic `Z_raw = sup |cᵀ ĝ|/√(cᵀ Σ c)` over all `c` that are not in the kernel of `Σ`. It is meant for `ĝ` in
the range of `Σ`. For other vectors the supremum is infinite if `Σ ≠ 0`, and Lean gives it the value `0`. For `Σ = 0` there is no
such `c`, and the theorems ask for `Σ ≠ 0`. -/
noncomputable def zRaw (Cov : Matrix κ κ ℝ) (g : κ → ℝ) : ℝ :=
  sSup {x | ∃ c, Cov *ᵥ c ≠ 0 ∧ x = |c ⬝ᵥ g| / √(c ⬝ᵥ (Cov *ᵥ c))}
/-- The root of the pseudoinverse, `Σ^{+/2}`: `λ ↦ 1/√λ` on the positive eigenvalues, `0` on the kernel. -/
noncomputable def pinvSqrt (Cov : Matrix κ κ ℝ) : Matrix κ κ ℝ := cfc (fun x : ℝ => (√x)⁻¹) Cov
/-- The guarded functional `I_eff(c; z) = max(0, cᵀ ĝ - (√K + z) √(cᵀ Σ c))` with `K` test fields. -/
noncomputable def guarded (Cov : Matrix κ κ ℝ) (g : κ → ℝ) (z : ℝ) (c : κ → ℝ) : ℝ :=
  max 0 (c ⬝ᵥ g - (√(Fintype.card κ) + z) * √(c ⬝ᵥ (Cov *ᵥ c)))
/-- The value of the boundary functional on a set `O` of pixels, times two, for the coefficients `c`: `2 𝓘_O(w(c))`. -/
noncomputable def splitValue (dA : ℝ) (w : κ → ι → Fin 2 → ℝ) (Bz : ι → ℝ) (O : Finset ι) (bH : ι × Fin 2 → ℝ) (c : κ → ℝ) : ℝ :=
  2 * (dA / (4 * π) * ∑ j ∈ O, (∑ i, (∑ k, c k * w k j i) * bH (j, i)) * Bz j)
/-- Its standard deviation for independent noise of the horizontal field with the deviations `σ_H`. -/
noncomputable def splitDeviation (dA : ℝ) (w : κ → ι → Fin 2 → ℝ) (Bz : ι → ℝ) (O : Finset ι) (σH : ι × Fin 2 → ℝ) (c : κ → ℝ) :
    ℝ :=
  √((2 * (dA / (4 * π))) ^ 2 * ∑ j ∈ O, ∑ i, ((∑ k, c k * w k j i) * Bz j * σH (j, i)) ^ 2)
end

/-! ## The compared theorems -/
/-- **Lemma 0 (1)**, inside the corona: the potential field of a measurable part `S` of the photosphere with an integrable
vertical field is free of divergence and curl, and `∇·T_M = 0`. -/
theorem cutoutField_exact {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) {f : (Fin 2 → ℝ) → ℝ} (hf : IntegrableOn f S) {r : Vec3}
    (hr : r ∈ corona) :
    DifferentiableAt ℝ (potFieldOn S f) r ∧ div (potFieldOn S f) r = 0 ∧ curl (potFieldOn S f) r = 0 ∧
      divMat (fun y => maxwellStress (potFieldOn S f y)) r = 0 := by sorry
/-- **Lemma 0 (1)**, the limit from above, for a vertical field that is integrable on `Σ₀`: at every Lebesgue point of it in the interior of `Σ₀`,
hence almost everywhere on `Σ₀`, the vertical component of the potential field tends to the vertical field. -/
theorem cutoutField_normal (C : Cutout) {f : (Fin 2 → ℝ) → ℝ} (hf : IntegrableOn f C.base) :
    (∀ s ∈ interior C.base, Tendsto (fun δ => ⨍ t in Metric.closedBall s δ, |f t - f s|) (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun z => potFieldOn C.base f (lift s z) 2) (𝓝[>] 0) (𝓝 (f s))) ∧
      ∀ᵐ s ∂volume.restrict C.base, Tendsto (fun z => potFieldOn C.base f (lift s z) 2) (𝓝[>] 0) (𝓝 (f s)) := by sorry
/-- **Lemma 0 (1)**, pixel data: at an inner point of the common side of two neighbouring pixels with the values `β₁`,
`β₂`, along `x` or along `y`, the vertical component of their potential field tends to the average of the values. -/
theorem pixel_jump {Δx Δy : ℝ} (hx : 0 < Δx) (hy : 0 < Δy) (xj yk β₁ β₂ : ℝ) : (∀ y, |y - yk| < Δy / 2 →
      Tendsto (fun z => potFieldOn (pixel xj yk Δx Δy) (fun _ => β₁) ![xj + Δx / 2, y, z] 2 +
        potFieldOn (pixel (xj + Δx) yk Δx Δy) (fun _ => β₂) ![xj + Δx / 2, y, z] 2) (𝓝[>] 0) (𝓝 ((β₁ + β₂) / 2))) ∧
    ∀ x, |x - xj| < Δx / 2 → Tendsto (fun z => potFieldOn (pixel xj yk Δx Δy) (fun _ => β₁) ![x, yk + Δy / 2, z] 2 +
        potFieldOn (pixel xj (yk + Δy) Δx Δy) (fun _ => β₂) ![x, yk + Δy / 2, z] 2) (𝓝[>] 0) (𝓝 ((β₁ + β₂) / 2)) := by sorry
/-- **Lemma 0 (1)**, boundary values: the potential field of the cutout has boundary values in `L²(Σ₀)`, for every
square-integrable vertical field. Their vertical component is the given one almost everywhere, and the field has
finite energy in the box. -/
theorem cutout_trace (C : Cutout) {Bobs : (Fin 2 → ℝ) → Vec3} (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) :
    HasTrace C.base (C.pot Bobs) (C.potTrace Bobs) ∧ (∀ᵐ s ∂volume.restrict C.base, C.potTrace Bobs s 2 = Bobs s 2) ∧
      IntegrableOn (fun r => C.pot Bobs r ⬝ᵥ C.pot Bobs r) C.box := by sorry
/-- **Lemma 0 (1)**, the boundary values of `b̃ = B - B_pot^{Σ₀}`: if the measurable field `B` has square-integrable
boundary values on `Σ₀`, so has `b̃`, and their vertical component is zero almost everywhere, whatever the net flux
through `Σ₀` is. -/
theorem cutout_remainder_trace (C : Cutout) {B : Vec3 → Vec3} {Bobs : (Fin 2 → ℝ) → Vec3}
    (_hB : AEStronglyMeasurable B (volume.restrict C.box)) (h : HasTrace C.base B Bobs) (h₀ : MemLp Bobs 2 (volume.restrict C.base)) :
    HasTrace C.base (fun r => B r - C.pot Bobs r) (fun s => Bobs s - C.potTrace Bobs s) ∧
      ∀ᵐ s ∂volume.restrict C.base, (Bobs s - C.potTrace Bobs s) 2 = 0 := by sorry
/-- **Lemma 0 (1)**, the edge: if the vertical field is Hölder continuous on the closed rectangle `Σ₀`, the horizontal
potential field is at most `M (1 + |ln d|)` at the distance `d` from the edge. It is square-integrable in the box.
Every test field is at most `M_ψ d` there, with a constant `M_ψ` of its own, so its product with the potential field
tends to zero at the edge. -/
theorem edge_singularity (C : Cutout) {f : (Fin 2 → ℝ) → ℝ} {K α : NNReal} (hα : 0 < α) (hf : HolderOnWith K α f C.base) :
    (∃ M, ∀ r ∈ C.box, ∀ i : Fin 3, i ≠ 2 → |potFieldOn C.base f r i| ≤ M * (1 + |Real.log (Metric.infDist r C.edge)|)) ∧
      IntegrableOn (fun r => potFieldOn C.base f r ⬝ᵥ potFieldOn C.base f r) C.box ∧
      ∀ ψ, C.IsTest ψ → (∃ M, ∀ r ∈ C.box, eucl (testField ψ r) ≤ M * Metric.infDist r C.edge) ∧
        ∀ e ∈ C.edge, Tendsto (fun r => testField ψ r ⬝ᵥ potFieldOn C.base f r) (𝓝[C.box] e) (𝓝 0) := by sorry
/-- **Lemma 0 (2)**, equation (4). Let the measurable field `B` have finite free energy in the half-space, measured
from the potential field of the vertical component of `B₀`; that `B₀` are the boundary values of `B` is not needed.
Let `B_ext` be the potential field of the flux outside `Σ₀`. Then `B_pot = B_pot^{Σ₀} + B_ext`. If `B_ext` has finite
energy in a measurable volume `Ω` above the photosphere, so has `B - B_pot^{Σ₀}`, and
`√E_free ≥ √E_free(Ω) ≥ max(0, √Ẽ_free(Ω) - √E_ext(Ω))`. For `Ω = Ω_B` the energy `Ẽ_free(Ω)` is `C.freeEnergy B B₀`,
and `Ω` can also be a box at a distance from the edge of `Σ₀`. -/
theorem exterior_triangle (C : Cutout) {B : Vec3 → Vec3} {B₀ : (Fin 2 → ℝ) → Vec3} (h : HasFreeEnergy B B₀) {Ω : Set Vec3}
    (hΩ : MeasurableSet Ω) (hsub : Ω ⊆ corona)
    (hext : IntegrableOn (fun r => potFieldOn C.baseᶜ (fun s => B₀ s 2) r ⬝ᵥ potFieldOn C.baseᶜ (fun s => B₀ s 2) r) Ω) :
    (∀ r ∈ corona, potField B₀ r = C.pot B₀ r + potFieldOn C.baseᶜ (fun s => B₀ s 2) r) ∧
      IntegrableOn (fun r => (B r - C.pot B₀ r) ⬝ᵥ (B r - C.pot B₀ r)) Ω ∧
      √(energy (volume.restrict Ω) fun r => B r - potField B₀ r) ≤ √(freeEnergy B B₀) ∧
      max 0 (√(energy (volume.restrict Ω) fun r => B r - C.pot B₀ r) -
          √(energy (volume.restrict Ω) (potFieldOn C.baseᶜ fun s => B₀ s 2))) ≤
        √(energy (volume.restrict Ω) fun r => B r - potField B₀ r) := by sorry
/-- **Lemma 0 (2)**, flux at a distance: if the flux outside comes from a measurable set `S` whose points have at least the
distance `D > 0` from the box, and the vertical field `B_z` is integrable on `S` with `Φ = ∫_S |B_z|`, then
`|B_ext| ≤ Φ/(2π D²)` in the box and `E_ext(Ω_B) ≤ Φ² |Ω_B|/(32 π³ D⁴)`. -/
theorem exterior_far (C : Cutout) {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) {f : (Fin 2 → ℝ) → ℝ} (hf : IntegrableOn f S)
    {D : ℝ} (hD : 0 < D) (hd : ∀ r ∈ C.box, ∀ s ∈ S, D ≤ eucl (r - photo s)) :
    (∀ r ∈ C.box, eucl (potFieldOn S f r) ≤ (∫ s in S, |f s|) / (2 * π * D ^ 2)) ∧
      energy (volume.restrict C.box) (potFieldOn S f) ≤
        (∫ s in S, |f s|) ^ 2 * volume.real C.box / (32 * π ^ 3 * D ^ 4) := by sorry
/-- **Lemma 0 (2)**, a quiet surrounding: if `B_z` is integrable on a measurable set `S` with `|B_z| ≤ B_qs`, and all points of `S`
have distances between `D > 0` and `2 R ≥ D` from the points of the box, then
`E_ext(Ω_B) ≤ B_qs² |Ω_B| ln²(2R/D)/(8π)`. -/
theorem exterior_quiet (C : Cutout) {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) {f : (Fin 2 → ℝ) → ℝ} (hf : IntegrableOn f S)
    {Bqs R D : ℝ} (hD : 0 < D) (hDR : D ≤ 2 * R) (hq : ∀ s ∈ S, |f s| ≤ Bqs)
    (hd : ∀ r ∈ C.box, ∀ s ∈ S, D ≤ eucl (r - photo s) ∧ eucl (r - photo s) ≤ 2 * R) :
    energy (volume.restrict C.box) (potFieldOn S f) ≤
      1 / (8 * π) * Bqs ^ 2 * volume.real C.box * Real.log (2 * R / D) ^ 2 := by sorry
/-- **Lemma 0 (2)**, a potential field with flux outside the cutout. The field is `B_pot` in the whole half-space, for a
`B_z` with `B_z/(1 + |s|²)` integrable over the plane, and with square-integrable boundary values `B₀` on the footprint.
So its free energy is zero. On the footprint the difference between its boundary values and those of the cutout field is
`B_ext`. If at one inner point of the footprint, near which `B_z` is continuously differentiable, `∇_H B_z` is not
collinear with the horizontal part of `B_ext`, then the bound (8) is positive for some test field. So it is a bound for
the energy in the box and not for the free energy in the half-space. -/
theorem exterior_shear (C : Cutout) {B₀ : (Fin 2 → ℝ) → Vec3} (hf : Integrable fun s : Fin 2 → ℝ => B₀ s 2 / (1 + s ⬝ᵥ s))
    (hobs : MemLp B₀ 2 (volume.restrict C.base)) (ht : HasTrace C.base (potField B₀) B₀) :
    freeEnergy (potField B₀) B₀ = 0 ∧
      (∀ᵐ s ∂volume.restrict C.base, B₀ s - C.potTrace B₀ s = potFieldOn C.baseᶜ (fun s => B₀ s 2) (photo s)) ∧
      ∀ s₀ ∈ interior C.base, ContDiffAt ℝ 1 (fun s => B₀ s 2) s₀ →
        fderiv ℝ (fun s => B₀ s 2) s₀ (Pi.single 0 1) * potFieldOn C.baseᶜ (fun s => B₀ s 2) (photo s₀) 1 -
          fderiv ℝ (fun s => B₀ s 2) s₀ (Pi.single 1 1) * potFieldOn C.baseᶜ (fun s => B₀ s 2) (photo s₀) 0 ≠ 0 →
        ∃ ψ, C.IsTest ψ ∧ 0 < C.quadraticBound B₀ ψ := by sorry
/-- **Lemma 0 (3)**, equation (5): the potential field above a pixel with the constant vertical field `β`. -/
theorem pixel_field {Δx Δy : ℝ} (hx : 0 < Δx) (hy : 0 < Δy) (xj yk β : ℝ) (x y : ℝ) {z : ℝ} (hz : 0 < z) :
    potFieldOn (pixel xj yk Δx Δy) (fun _ => β) ![x, y, z] =
      β • ![Gx (x - xj - Δx / 2) (x - xj + Δx / 2) (y - yk - Δy / 2) (y - yk + Δy / 2) z,
        Gy (x - xj - Δx / 2) (x - xj + Δx / 2) (y - yk - Δy / 2) (y - yk + Δy / 2) z,
        Gz (x - xj - Δx / 2) (x - xj + Δx / 2) (y - yk - Δy / 2) (y - yk + Δy / 2) z] := by sorry
/-- **Lemma 0 (3)**, equation (5) for pixel data: if the vertical field has the constant value `β q` on every pixel
`q` of a finite part `J` of a grid, then at every height `z > 0` the potential field of these pixels is the sum of the kernels with the weights
`β q`. -/
theorem pixel_array {Δx Δy : ℝ} (hx : 0 < Δx) (hy : 0 < Δy) (x₀ y₀ : ℝ) (J : Finset (ℤ × ℤ)) (β : ℤ × ℤ → ℝ)
    {f : (Fin 2 → ℝ) → ℝ}
    (hf : ∀ q ∈ J, ∀ᵐ s ∂volume.restrict (pixel (x₀ + q.1 * Δx) (y₀ + q.2 * Δy) Δx Δy), f s = β q) (x y : ℝ) {z : ℝ}
    (hz : 0 < z) :
    let u := fun q : ℤ × ℤ => x - (x₀ + q.1 * Δx)
    let v := fun q : ℤ × ℤ => y - (y₀ + q.2 * Δy)
    potFieldOn (⋃ q ∈ J, pixel (x₀ + q.1 * Δx) (y₀ + q.2 * Δy) Δx Δy) f ![x, y, z] =
      ∑ q ∈ J, β q • ![Gx (u q - Δx / 2) (u q + Δx / 2) (v q - Δy / 2) (v q + Δy / 2) z,
        Gy (u q - Δx / 2) (u q + Δx / 2) (v q - Δy / 2) (v q + Δy / 2) z,
        Gz (u q - Δx / 2) (u q + Δx / 2) (v q - Δy / 2) (v q + Δy / 2) z] := by sorry
/-- **Lemma 0 (3)**, the limits `z → 0⁺` at the centres of the pixels, `m` columns and `n` rows away: `G_x` and `G_y`
tend to their finite values at `z = 0`, which are zero on the pixel itself, and `G_z` tends to `1` on the pixel itself
and to `0` elsewhere. -/
theorem pixel_limits {Δx Δy : ℝ} (hx : 0 < Δx) (hy : 0 < Δy) (m n : ℤ) :
    let u₁ := m * Δx - Δx / 2; let u₂ := m * Δx + Δx / 2; let v₁ := n * Δy - Δy / 2; let v₂ := n * Δy + Δy / 2
    Tendsto (Gx u₁ u₂ v₁ v₂) (𝓝[>] 0) (𝓝 (Gx u₁ u₂ v₁ v₂ 0)) ∧ Tendsto (Gy u₁ u₂ v₁ v₂) (𝓝[>] 0) (𝓝 (Gy u₁ u₂ v₁ v₂ 0)) ∧
      (m = 0 → Gx u₁ u₂ v₁ v₂ 0 = 0) ∧ (n = 0 → Gy u₁ u₂ v₁ v₂ 0 = 0) ∧
      Tendsto (Gz u₁ u₂ v₁ v₂) (𝓝[>] 0) (𝓝 (if m = 0 ∧ n = 0 then 1 else 0)) := by sorry
/-- **Lemma 0 (3)**, the slope term: for the linear vertical field `β + a (x' - x_j) + c (y' - y_k)` on the pixel, the
potential field over the centre tends to `(-(Δy/π) arsinh(Δx/Δy) a, -(Δx/π) arsinh(Δy/Δx) c, β)`. -/
theorem pixel_slope {Δx Δy : ℝ} (hx : 0 < Δx) (hy : 0 < Δy) (xj yk β a c : ℝ) :
    Tendsto (fun z => potFieldOn (pixel xj yk Δx Δy) (fun s => β + a * (s 0 - xj) + c * (s 1 - yk)) ![xj, yk, z]) (𝓝[>] 0)
      (𝓝 ![-(Δy / π) * arsinh (Δx / Δy) * a, -(Δx / π) * arsinh (Δy / Δx) * c, β]) := by sorry
/-- **Theorem 1**, the number `u₁`: it is the first positive root of `j₂`, and `j₁` is negative there. -/
theorem firstRoot_spec : 5.763459 < firstRoot ∧ firstRoot < 5.76346 ∧ sj2 firstRoot = 0 ∧ sj1 firstRoot < 0 ∧
    ∀ u, 0 < u → u < firstRoot → 0 < sj2 u := by sorry
section
variable {g : ℝ → ℝ} {B₁ : Vec3 → Vec3} {p₁ ρ₁ : Vec3 → ℝ} {B₀ : (Fin 2 → ℝ) → Vec3} {R pamb : ℝ} {c : Vec3}
/-- **Theorem 1.** Let `(B₁, p₁, ρ₁)` be an equilibrium in the half-space with continuous field and pressure, positive pressure, finite energy,
finite free energy and the photospheric values `B₀`, whose field vanishes and whose pressure is at least `p_amb` in
the ball of radius `R` around `c`, strictly above the photosphere. For every `c₀ ≠ 0` with `-δp < p_amb`, the field
`B₂ = B₁ + δB` with the pressure `p₂ = p₁ + δp` and the same density is an equilibrium of the same kind with the same
photospheric values `B₀`. The added field is Lipschitz continuous and vanishes outside the ball, so there is no
current sheet on the sphere. The free energy grows by the energy of the cavity, `E_cav = -3 ∫ δp ≤ 4π p_amb R³`. -/
theorem cavity_equilibrium (h : IsCoronalEquilibrium g B₁ p₁ ρ₁ B₀) (hE : HasFreeEnergy B₁ B₀) (hR : 0 < R)
    (hc : R < c 2) (hB : ∀ r, eucl (r - c) < R → B₁ r = 0) (hp : ∀ r, eucl (r - c) < R → pamb ≤ p₁ r) {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hamb : ∀ y, -cavityPressure c₀ R y < pamb) :
    IsCoronalEquilibrium g (fun r => B₁ r + cavityField c₀ R (r - c)) (fun r => p₁ r + cavityPressure c₀ R (r - c)) ρ₁
        B₀ ∧
      HasFreeEnergy (fun r => B₁ r + cavityField c₀ R (r - c)) B₀ ∧
      (∃ K, LipschitzWith K (cavityField c₀ R)) ∧
      (∀ y, R ≤ eucl y → cavityField c₀ R y = 0 ∧ cavityPressure c₀ R y = 0) ∧
      freeEnergy (fun r => B₁ r + cavityField c₀ R (r - c)) B₀ = freeEnergy B₁ B₀ + energy volume (cavityField c₀ R) ∧
      0 < energy volume (cavityField c₀ R) ∧
      energy volume (cavityField c₀ R) = -3 * ∫ y, cavityPressure c₀ R y ∧
      energy volume (cavityField c₀ R) ≤ 4 * π * pamb * R ^ 3 := by sorry
/-- **Theorem 1**, the dependence on the amplitude and the radius: `E_cav = κ c₀² R⁷` with a positive number `κ`. -/
theorem cavityEnergy_scaling :
    ∃ κ > 0, ∀ c₀ R : ℝ, 0 < R → energy volume (cavityField c₀ R) = κ * c₀ ^ 2 * R ^ 7 := by sorry
/-- **Theorem 1**, no upper bound: start from an equilibrium in the half-space with continuous field and pressure, positive
pressure, finite energy and finite free energy, whose field
vanishes in a ball strictly above the photosphere. If a uniform pressure may be added, there are equilibria with the
same photospheric values `B₀` and with free energy above any given number `M`. They differ from the first equilibrium
only in the ball, apart from the uniform pressure. -/
theorem freeEnergy_unbounded (h : IsCoronalEquilibrium g B₁ p₁ ρ₁ B₀) (hE : HasFreeEnergy B₁ B₀) (hR : 0 < R) (hc : R < c 2)
    (hB : ∀ r, eucl (r - c) < R → B₁ r = 0) (M : ℝ) :
    ∃ (B₂ : Vec3 → Vec3) (p₂ : Vec3 → ℝ), IsCoronalEquilibrium g B₂ p₂ ρ₁ B₀ ∧ HasFreeEnergy B₂ B₀ ∧
      (∃ q ≥ 0, ∀ r, R ≤ eucl (r - c) → B₂ r = B₁ r ∧ p₂ r = p₁ r + q) ∧ M < freeEnergy B₂ B₀ := by sorry
end
section
variable {C : Cutout} {g : ℝ → ℝ} {B : Vec3 → Vec3} {p ρ : Vec3 → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3} {ψ : Vec3 → ℝ}
/-- **Theorem 2A (1).** For every equilibrium with finite energy in the cutout and the observed values on `Σ₀`, with
any integrable pressure and any locally integrable weight `ρ g`, and for every test field:
`𝓘(w) = -∫ (b̃ᵀ S_w B_pot/(2π) + b̃ᵀ S_w b̃/(4π))`. Pressure and gravity do not occur. -/
theorem weak_identity (h : C.IsEquilibrium g B p ρ Bobs) (hψ : C.IsTest ψ) : C.shear Bobs ψ = -∫ r in C.box,
      (1 / (2 * π) * ((B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ C.pot Bobs r)) +
        1 / (4 * π) * ((B r - C.pot Bobs r) ⬝ᵥ (strain ψ r *ᵥ (B r - C.pot Bobs r)))) := by sorry
/-- **Theorem 2A (2).** For every equilibrium in the cutout with the observed values on `Σ₀` and every test field: the
energy `Ẽ_free(Ω_B)` is at least `E_LB^{(C₁, C₂)}(w)`, which is positive if `𝓘(w) ≠ 0`. If `C₂ = 0`, the strain is
zero in the box, `𝓘(w) = 0`, and the bound is `0`. -/
theorem quadraticBound_le (h : C.IsEquilibrium g B p ρ Bobs) (hψ : C.IsTest ψ) :
    C.quadraticBound Bobs ψ ≤ C.freeEnergy B Bobs ∧ (C.shear Bobs ψ ≠ 0 → 0 < C.quadraticBound Bobs ψ) ∧
      (C.C₂ ψ = 0 → (∀ r ∈ C.box, strain ψ r = 0) ∧ C.shear Bobs ψ = 0 ∧ C.quadraticBound Bobs ψ = 0) := by sorry
end
section
variable {g : ℝ → ℝ} {b P : ℝ × ℝ → Vec3} {p ρ : ℝ × ℝ → ℝ} {b₀ : ℝ → Vec3}
/-- **Theorem 2A (3).** For an equilibrium that does not depend on `y`, with finite energy and no net torque, the
distance `W_sh = (1/4π) W₁((B_y B_z)⁺, (B_y B_z)⁻)` is finite and at most `2 √(E_tor E_pol)`. For every potential
field `P` of the arcade (`IsArcadePotential`) with the energy `E_pot > 0`, the energy of `B - P` satisfies (9): it is at
least `W_sh²/(4 E_pot)` if `W_sh ≤ 2 E_pot`, and at least `W_sh - E_pot` otherwise. -/
theorem arcade_bound (h : IsArcade g b p ρ b₀) : shearDistance b₀ ≠ ⊤ ∧
      (shearDistance b₀).toReal ≤ 2 * √(arcadeEnergy (fun q => ![0, b q 1, 0]) * arcadeEnergy fun q => ![b q 0, 0, b q 2]) ∧
      ∀ P : ℝ × ℝ → Vec3, IsArcadePotential P b₀ → 0 < arcadeEnergy P →
        arcadeLB (shearDistance b₀).toReal (arcadeEnergy P) ≤ arcadeEnergy fun q => b q - P q := by sorry
end
/-- **Theorem 2A (3)**, the scaling. The arcade `linearArcade k α` with `|α| < k` satisfies `∇ × B = α B` and
`∇·B = 0`, and `linearArcade k 0` is the potential field with the same vertical component on the photosphere. Per
period `2π/k`, with `E_pot = 1/(8k²)`: the free energy is `(k/√(k² - α²) - 1) E_pot`, the shear distance is
`|α|/(4π k³) ≤ 2 E_pot`, and the bound (9) is `(α²/(π² k²)) E_pot`. For `α² ≤ k²/2` the free energy lies between
`(α²/(2k²)) E_pot` and `(α²/k²) E_pot`. So both are of the order `(α²/k²) E_pot`. -/
theorem linearArcade_scaling {k α : ℝ} (hk : 0 < k) (hα : |α| < k) :
    let E := periodEnergy k (linearArcade k 0)
    let F := periodEnergy k fun q => linearArcade k α q - linearArcade k 0 q
    (∀ r, curl (extrude (linearArcade k α)) r = α • extrude (linearArcade k α) r ∧ div (extrude (linearArcade k α)) r = 0) ∧
      (∀ x, linearArcade k α (x, 0) 2 = linearArcade k 0 (x, 0) 2) ∧ E = 1 / (8 * k ^ 2) ∧
      F = (k / √(k ^ 2 - α ^ 2) - 1) * E ∧ periodShear k α = |α| / (4 * π * k ^ 3) ∧ periodShear k α ≤ 2 * E ∧
      arcadeLB (periodShear k α) E = α ^ 2 / (π ^ 2 * k ^ 2) * E ∧
      (α ^ 2 ≤ k ^ 2 / 2 → α ^ 2 / (2 * k ^ 2) * E ≤ F ∧ F ≤ α ^ 2 / k ^ 2 * E) := by sorry
section
variable {C : Cutout} {g : ℝ → ℝ} {B : Vec3 → Vec3} {p ρ : Vec3 → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3} {ψ : Vec3 → ℝ}
/-- **Theorem 2B**, the bound (10), for every equilibrium in the cutout with the observed values on `Σ₀` and every `w`
in `𝒞_Schur`: the integrand is integrable, and `Ẽ_free(Ω_B) ≥ 𝒥(w)`. -/
theorem schurBound_le (h : C.IsEquilibrium g B p ρ Bobs) (hψ : C.IsSchur ψ) :
    IntegrableOn (C.schurDensity Bobs ψ) C.box ∧ C.schurBound Bobs ψ ≤ C.freeEnergy B Bobs := by sorry
end
section
variable {C : Cutout} {g : ℝ → ℝ} {B : Vec3 → Vec3} {p ρ : Vec3 → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3} {Cov : (Fin 2 → ℝ) → Mat3}
/-- **Theorem 2B**, the uniform margin: for `w` in `𝒞_Schur` the matrix `I₃ + 2 S_w` is at least `δ I₃` on the closed
box, with one `δ > 0`. -/
theorem schur_margin {ψ : Vec3 → ℝ} (hψ : C.IsSchur ψ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ C.closedBox, (1 + (2 : ℝ) • strain ψ r - δ • (1 : Mat3)).PosSemidef := by sorry
end
section
variable {C : Cutout} {g : ℝ → ℝ} {B : Vec3 → Vec3} {p ρ : Vec3 → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3} {ψ : Vec3 → ℝ}
/-- **Theorem 2B**, concavity, for square-integrable observed values: `𝒞_Schur` is convex and `𝒥` is concave on it.
Along a variation `δ` by a test stream function, with `S_δ (I₃ + 2 S_w)⁻¹ B_pot ≠ 0` at some point of the box, `𝒥` is
strictly concave on the part of the line that lies in `𝒞_Schur`. -/
theorem schurBound_concave (h : MemLp Bobs 2 (volume.restrict C.base)) :
    ConcaveOn ℝ {ψ | C.IsSchur ψ} (C.schurBound Bobs) ∧ ∀ ψ δ, C.IsSchur ψ → C.IsTest δ →
        (∃ r ∈ C.box, strain δ r *ᵥ ((1 + (2 : ℝ) • strain ψ r)⁻¹ *ᵥ C.pot Bobs r) ≠ 0) →
        StrictConcaveOn ℝ {t : ℝ | C.IsSchur (ψ + t • δ)} fun t => C.schurBound Bobs (ψ + t • δ) := by sorry
/-- **Theorem 2B**, the semidefinite program (11), for square-integrable observed values: the feasible pairs form a
convex set, and the objective is affine on it. Over any set `V` of stream functions, for instance the span of finitely
many, its supremum is the supremum of `𝒥` over the members of `V` in `𝒞_Schur`. -/
theorem schur_program (h : MemLp Bobs 2 (volume.restrict C.base)) :
    Convex ℝ {x : (Vec3 → ℝ) × (Vec3 → ℝ) | C.IsLMI Bobs x.1 x.2} ∧
      (∀ x y : (Vec3 → ℝ) × (Vec3 → ℝ), C.IsLMI Bobs x.1 x.2 → C.IsLMI Bobs y.1 y.2 → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        C.lmiValue Bobs (a • x.1 + b • y.1) (a • x.2 + b • y.2) = a * C.lmiValue Bobs x.1 x.2 + b * C.lmiValue Bobs y.1 y.2) ∧
      ∀ V : Set (Vec3 → ℝ),
        sSup {e : EReal | ∃ ψ ∈ V, ∃ t, C.IsLMI Bobs ψ t ∧ e = ((C.lmiValue Bobs ψ t : ℝ) : EReal)} =
          sSup {e : EReal | ∃ ψ ∈ V, C.IsSchur ψ ∧ e = ((C.schurBound Bobs ψ : ℝ) : EReal)} := by sorry
end
section
variable {C : Cutout} {g : ℝ → ℝ} {B v : Vec3 → Vec3} {p ρ : Vec3 → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3} {ψ : Vec3 → ℝ}
/-- **Theorem 2C.** For every steady flow in the cutout with `ρ ≥ 0`, finite magnetic and kinetic energy, a locally integrable
mass flux, an integrable pressure and no horizontal momentum flux through `Σ₀`, and for every `w` in `𝒞_Schur`:
`Ẽ_free(Ω_B) + 2 ‖S_w‖ E_kin(Ω_B) ≥ 𝒥(w)`. Here `‖S_w‖ < 1`, so `Ẽ_free(Ω_B) + 2 E_kin(Ω_B) ≥ 𝒥(w)`. -/
theorem flow_bound (h : C.IsFlow g B v p ρ Bobs) (hψ : C.IsSchur ψ) :
    C.schurBound Bobs ψ ≤ C.freeEnergy B Bobs + 2 * C.strainNorm ψ * C.kineticEnergy v ρ ∧
      C.strainNorm ψ < 1 ∧ C.schurBound Bobs ψ ≤ C.freeEnergy B Bobs + 2 * C.kineticEnergy v ρ := by sorry
end
section
variable {C : Cutout} {g : ℝ → ℝ} {B : Vec3 → Vec3} {p ρ : Vec3 → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3} {Cov : (Fin 2 → ℝ) → Mat3}
/-- **Theorem 3 (1)**, the bound, for square-integrable observed values, every noise level `τ ≥ 0` and positive definite
covariances: the objective is not negative on the feasible points. For every equilibrium of the class `K` whose boundary values `B₀` are within the noise of
the observed ones, `E_LB^Shor(Ω_B)` is at most the energy of `B - B_pot^{Σ₀}` in the box, where the reference field
belongs to the observed boundary values. For `τ = 0` this energy is `Ẽ_free(Ω_B)`. -/
theorem shorBound_le (h : MemLp Bobs 2 (volume.restrict C.base)) (hC : ∀ s ∈ C.base, (Cov s).PosDef) (K : Set ShorPoint)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ C.shorBound g Bobs Cov τ K ∧ ∀ B₀ : (Fin 2 → ℝ) → Vec3, C.IsEquilibrium g B p ρ B₀ → physicalPoint B p ρ ∈ K →
        (∀ᵐ s ∂volume.restrict C.base, (B₀ s - Bobs s) ⬝ᵥ ((Cov s)⁻¹ *ᵥ (B₀ s - Bobs s)) ≤ τ ^ 2) →
        C.shorBound g Bobs Cov τ K ≤ ((C.freeEnergy B Bobs : ℝ) : EReal) := by sorry
/-- **Theorem 3 (1)**, the slack: `Q = B Bᵀ` holds almost everywhere if and only if the `4 × 4` moment matrix has rank
`1` almost everywhere. Rank `1` of `Q` alone is not enough: `Q = diag(1, 0, 0)` and `B = (1/2, 0, 0)`. -/
theorem slack_zero_iff (Ω : Set Vec3) (Q : Vec3 → Mat3) (B : Vec3 → Vec3) :
    ((∀ᵐ r ∂volume.restrict Ω, Q r - vecMulVec (B r) (B r) = 0) ↔
        ∀ᵐ r ∂volume.restrict Ω, (momentMatrix (Q r) (B r)).rank = 1) ∧
      (!![1, 0, 0; 0, 0, 0; 0, 0, 0] : Mat3).rank = 1 ∧ (momentMatrix !![1, 0, 0; 0, 0, 0; 0, 0, 0] ![1 / 2, 0, 0]).PosSemidef ∧
      (!![1, 0, 0; 0, 0, 0; 0, 0, 0] : Mat3) - vecMulVec ![1 / 2, 0, 0] ![1 / 2, 0, 0] ≠ 0 := by sorry
/-- **Theorem 3**, the program (13) is convex, for positive definite covariances and a square-integrable observed
vertical component: convex combinations of feasible points are feasible, and the objective is affine on them. Two feasible points of `𝒦_FF`, or of
`𝒦_MHS⁺`, have their convex combinations in the same class. -/
theorem shor_convex (C : Cutout) (g : ℝ → ℝ) {Bobs : (Fin 2 → ℝ) → Vec3} (Cov : (Fin 2 → ℝ) → Mat3)
    (hC : ∀ s ∈ C.base, (Cov s).PosDef) (τ : ℝ) (h : MemLp (fun s => Bobs s 2) 2 (volume.restrict C.base)) (x y : ShorPoint)
    (hx : x.IsFeasible C.box C.box C.base g (noisyBoundary Bobs Cov τ))
    (hy : y.IsFeasible C.box C.box C.base g (noisyBoundary Bobs Cov τ)) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    let z : ShorPoint := ⟨a • x.B + b • y.B, a • x.Q + b • y.Q, a • x.p + b • y.p, a • x.ρ + b • y.ρ⟩
    z.IsFeasible C.box C.box C.base g (noisyBoundary Bobs Cov τ) ∧
      z.objective C.box (C.pot Bobs) = a * x.objective C.box (C.pot Bobs) + b * y.objective C.box (C.pot Bobs) ∧
      (x ∈ forceFreeClass C.box → y ∈ forceFreeClass C.box → z ∈ forceFreeClass C.box) ∧
      ∀ pmax ρmax : ℝ → ℝ, x ∈ boundedClass C.box pmax ρmax → y ∈ boundedClass C.box pmax ρmax →
        z ∈ boundedClass C.box pmax ρmax := by sorry
/-- **Theorem 3 (2)**, weak duality, without any equilibrium: `𝒥(w) ≤ E_LB^Shor(𝒦_MHS^free)` for every `w` in
`𝒞_Schur`, if the observed values are square-integrable and the boundary values are exact (`τ = 0`, with positive
definite covariances). -/
theorem schurBound_le_shorBound (h : MemLp Bobs 2 (volume.restrict C.base)) (hC : ∀ s ∈ C.base, (Cov s).PosDef)
    {ψ : Vec3 → ℝ} (hψ : C.IsSchur ψ) :
    ((C.schurBound Bobs ψ : ℝ) : EReal) ≤ C.shorBound g Bobs Cov 0 univ := by sorry
/-- **Theorem 3 (2)**, the chain (14), for exact boundary values (`τ = 0`, with positive definite covariances), any
two classes `K₁ ⊆ K₂` and every equilibrium of the class `K₁`: `Ẽ_free ≥ E^Shor(K₁) ≥ E^Shor(K₂) ≥ sup 𝒥 ≥ sup
E_LB^{(C₁, C₂)} ≥ 0`. In the paper `K₁` is `𝒦_MHS⁺` and `K₂` is `𝒦_MHS^free`, with the same condition on the
regularity of `p` and `ρ` in both. -/
theorem shor_hierarchy {K₁ K₂ : Set ShorPoint} (hK : K₁ ⊆ K₂) (h : C.IsEquilibrium g B p ρ Bobs)
    (h₁ : physicalPoint B p ρ ∈ K₁) (hC : ∀ s ∈ C.base, (Cov s).PosDef) :
    C.shorBound g Bobs Cov 0 K₁ ≤ ((C.freeEnergy B Bobs : ℝ) : EReal) ∧
      C.shorBound g Bobs Cov 0 K₂ ≤ C.shorBound g Bobs Cov 0 K₁ ∧
      sSup {e : EReal | ∃ ψ, C.IsSchur ψ ∧ e = ((C.schurBound Bobs ψ : ℝ) : EReal)} ≤ C.shorBound g Bobs Cov 0 K₂ ∧
      sSup {e : EReal | ∃ ψ, C.IsTest ψ ∧ e = ((C.quadraticBound Bobs ψ : ℝ) : EReal)} ≤
        sSup {e : EReal | ∃ ψ, C.IsSchur ψ ∧ e = ((C.schurBound Bobs ψ : ℝ) : EReal)} ∧
      0 ≤ sSup {e : EReal | ∃ ψ, C.IsTest ψ ∧ e = ((C.quadraticBound Bobs ψ : ℝ) : EReal)} := by sorry
end
/-- **Corollary 3A**, equation (15): a slack `R` acts as the pressure tensor `P_eff(R)`, an isotropic slack
`8π p_eff I₃` as a gas pressure, at the cost `3 p_eff`. `P_eff(R)` is positive semidefinite if and only if the largest
eigenvalue of `R` is at most half the trace. For a slack of rank `1` it is not. -/
theorem slack_as_pressure (B : Vec3) (R : Mat3) (hR : R.PosSemidef) (peff : ℝ) :
    liftedStress (vecMulVec B B + R) = maxwellStress B - effPressure R ∧
      ((effPressure R).PosSemidef ↔ ∀ v, v ⬝ᵥ (R *ᵥ v) ≤ 1 / 2 * R.trace * (v ⬝ᵥ v)) ∧
      (∀ e : Vec3, e ≠ 0 → ¬(effPressure (vecMulVec e e)).PosSemidef) ∧
      liftedStress (vecMulVec B B + (8 * π * peff) • (1 : Mat3)) = maxwellStress B - peff • (1 : Mat3) ∧
      1 / (8 * π) * (vecMulVec B B + (8 * π * peff) • (1 : Mat3)).trace = (B ⬝ᵥ B) / (8 * π) + 3 * peff := by sorry
/-- **Corollary 3A (1) (i).** Without pinned boundary stress, every equilibrium without gravity whose pressure `p > 0`
has boundary values `p₀` is feasible for the class `𝒦_FF`, with the slack `8π p I₃`, and the objective is
`Ẽ_free(Ω_B) + 3 ∫ p`. -/
theorem pressure_as_slack {C : Cutout} {B : Vec3 → Vec3} {p : Vec3 → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3}
    (h : C.IsEquilibrium 0 B p 0 Bobs) (hp : ∀ r ∈ C.box, 0 < p r) {p₀ : (Fin 2 → ℝ) → ℝ}
    (hm : AEStronglyMeasurable p₀ (volume.restrict C.base))
    (ht : Tendsto (fun z => ∫⁻ s in C.base, ENNReal.ofReal |p (lift s z) - p₀ s|) toPhotosphere (𝓝 0)) :
    let x : ShorPoint := ⟨B, fun r => vecMulVec (B r) (B r) + (8 * π * p r) • (1 : Mat3), 0, 0⟩
    x.IsFeasible C.box C.box C.base 0 (unpinnedBoundary Bobs) ∧ x ∈ forceFreeClass C.box ∧
      x.objective C.box (C.pot Bobs) = C.freeEnergy B Bobs + 3 * ∫ r in C.box, p r := by sorry
/-- **Corollary 3A (1) (ii)**, the explicit boundary layer: a periodic arcade with a periodic potential field `P` that has no
component along the arcade and is continuous up to the photosphere, and with any continuous sheared component `b(x)` with the
same period on the photosphere. Let `p₀ ≥ (b² + |P| |b|)/(8π)` in the part `z < η` of the slab. Let `f` be continuously
differentiable with `0 ≤ f ≤ 1`, `f(0) = 1`, and `f(s) = 0` for `s ≥ 1`. For `0 < ε ≤ η` the field
`B_ε = (P_x, f(z/ε) b(x), P_z)`, the matrix `Q_ε = P Pᵀ + 8π p₀ f(z/ε) I₃` and the pressure `p₀ (1 - f(z/ε))`, without
density, satisfy all constraints with the unpinned boundary condition. The pressure is continuously differentiable and lies
between `0` and `p₀`, and the objective is at most `3 L p₀ ε`. -/
theorem unpinned_layer {L H : ℝ} (hL : 0 < L) (hH : 0 < H) {P : Vec3 → Vec3} (hP : IsPotentialArcade L P) {b : ℝ → ℝ}
    (hb : Continuous b) (hper : ∀ x, b (x + L) = b x) (g : ℝ → ℝ) {p₀ η : ℝ} (hη : 0 < η)
    (hp₀ : ∀ r ∈ slab H, r 2 < η → (b (r 0) ^ 2 + eucl (P r) * |b (r 0)|) / (8 * π) ≤ p₀) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf1 : ∀ s, 0 ≤ f s ∧ f s ≤ 1) (h0 : f 0 = 1) (h1 : ∀ s, 1 ≤ s → f s = 0) :
    let Bobs := fun s : Fin 2 → ℝ => ![P (photo s) 0, b (s 0), P (photo s) 2]
    let x := fun ε : ℝ =>
      (⟨fun r => ![P r 0, f (r 2 / ε) * b (r 0), P r 2],
        fun r => vecMulVec (P r) (P r) + (8 * π * (p₀ * f (r 2 / ε))) • (1 : Mat3), fun r => p₀ - p₀ * f (r 2 / ε), 0⟩ : ShorPoint)
    ∀ ε > 0, ε ≤ η → (x ε).IsFeasible (slab H) (arcadeCell L H) (arcadeBase L) g (unpinnedBoundary Bobs) ∧
      x ε ∈ arcadeClass L ∧ ContDiff ℝ 1 (x ε).p ∧ (∀ r, 0 ≤ (x ε).p r ∧ (x ε).p r ≤ p₀) ∧
      (x ε).objective (arcadeCell L H) P ≤ 3 * L * p₀ * ε := by sorry
/-- **Corollary 3A (1) (ii).** A periodic arcade with a periodic potential field `P` that has no component along the arcade
and is continuous up to the photosphere, and with any continuous sheared component `b(x)` with the same period on the
photosphere. Without pinned boundary stress the value of the relaxation is zero for every class `K` that contains all points of
arcades with a continuously differentiable pressure and without density. The class `𝒦_MHS^free` of the paper, with the pressure in
`H¹` and the density in `L²`, is such a class. The value is also zero for the part of `K` in the class `𝒦_MHS⁺`, if the bound for
the pressure is at every height at least a constant `p₀` with `p₀ ≥ (b² + |P| |b|)/(8π)` near the photosphere, and the bound for
the density is not negative. -/
theorem unpinned_collapse {L H : ℝ} (hL : 0 < L) (hH : 0 < H) {P : Vec3 → Vec3} (hP : IsPotentialArcade L P) {b : ℝ → ℝ}
    (hb : Continuous b) (hper : ∀ x, b (x + L) = b x) (g : ℝ → ℝ) {K : Set ShorPoint}
    (hK : ∀ x ∈ arcadeClass L, ContDiff ℝ 1 x.p → x.ρ = 0 → x ∈ K) :
    let Bobs := fun s : Fin 2 → ℝ => ![P (photo s) 0, b (s 0), P (photo s) 2]
    shorValue (slab H) (arcadeCell L H) (arcadeBase L) g (unpinnedBoundary Bobs) K P = 0 ∧
      ∀ (pmax ρmax : ℝ → ℝ) (p₀ η : ℝ), 0 < η → (∀ z ∈ Ioo 0 H, p₀ ≤ pmax z ∧ 0 ≤ ρmax z) →
        (∀ r ∈ slab H, r 2 < η → (b (r 0) ^ 2 + eucl (P r) * |b (r 0)|) / (8 * π) ≤ p₀) →
        shorValue (slab H) (arcadeCell L H) (arcadeBase L) g (unpinnedBoundary Bobs)
          (K ∩ boundedClass (slab H) pmax ρmax) P = 0 := by sorry
/-- **Corollary 3A (2)**, exact pinning (`τ = 0`, with positive definite covariances): the slack vanishes on the
photosphere, and with it an isotropic pressure. For square-integrable observed values a test field from
`𝒞_Schur` with `𝒥(w) > 0` keeps the value of the relaxation positive. -/
theorem pinned_no_collapse {C : Cutout} {g : ℝ → ℝ} {Bobs : (Fin 2 → ℝ) → Vec3} {Cov : (Fin 2 → ℝ) → Mat3}
    (hC : ∀ s ∈ C.base, (Cov s).PosDef) :
    (∀ s ∈ C.base, ∀ b q, noisyBoundary Bobs Cov 0 s b q →
        q - vecMulVec b b = 0 ∧ ∀ peff : ℝ, q - vecMulVec b b = (8 * π * peff) • (1 : Mat3) → peff = 0) ∧
      (MemLp Bobs 2 (volume.restrict C.base) → ∀ ψ, C.IsSchur ψ → 0 < C.schurBound Bobs ψ →
        0 < C.shorBound g Bobs Cov 0 univ) := by sorry
/-- **Corollary 3A (2)**, pinning alone is not enough: for the boundary values `(0, b(x), 0)` with continuous `b` there are
equilibria without gravity and without slack, `B_ε = (0, f(z/ε) b(x), 0)` with the pressure `p₀ - |B_ε|²/(8π)`, whose energy is at
most a constant times `ε`, for `f` continuously differentiable with `f(0) = 1` and `f(s) = 0` for `s ≥ 1`. So without gravity,
for exact boundary values (`τ = 0`) and for every positive definite covariance the value of the relaxation is `0` over all
points, and if `b` is continuously differentiable, also for every class `𝒦` that contains all points with a continuously
differentiable pressure and without density, as `𝒦_MHS^free` does. -/
theorem pinned_layer (C : Cutout) {b : ℝ → ℝ} (hb : Continuous b) (p₀ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (h0 : f 0 = 1)
    (h1 : ∀ s, 1 ≤ s → f s = 0) :
    let Bobs := fun s : Fin 2 → ℝ => ![0, b (s 0), 0]
    ∃ K, ∀ ε > 0,
      C.IsEquilibrium 0 (fun r => ![0, f (r 2 / ε) * b (r 0), 0]) (fun r => p₀ - (f (r 2 / ε) * b (r 0)) ^ 2 / (8 * π)) 0
          Bobs ∧
        C.freeEnergy (fun r => ![0, f (r 2 / ε) * b (r 0), 0]) Bobs ≤ K * ε ∧
        ∀ Cov : (Fin 2 → ℝ) → Mat3, (∀ s ∈ C.base, (Cov s).PosDef) → C.shorBound 0 Bobs Cov 0 univ = 0 ∧
          (ContDiff ℝ 1 b → ∀ 𝒦 : Set ShorPoint, (∀ x : ShorPoint, ContDiff ℝ 1 x.p → x.ρ = 0 → x ∈ 𝒦) →
            C.shorBound 0 Bobs Cov 0 𝒦 = 0) := by sorry
/-- **Corollary 3A (2)**, noise with a positive definite covariance `Σ_obs`: every boundary value `b'` within the
noise is allowed with `q = b' b'ᵀ`. If `B_obs + a e` and `B_obs - a e` are within the noise, their average keeps the
field `B_obs` and has the slack `a² e eᵀ`. The slack of every allowed pair is positive semidefinite, and its trace is
at most `τ² tr Σ_obs`. -/
theorem noisy_slack {Bobs : (Fin 2 → ℝ) → Vec3} {Cov : (Fin 2 → ℝ) → Mat3} {s : Fin 2 → ℝ} (h : (Cov s).PosDef) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    (∀ b', (b' - Bobs s) ⬝ᵥ ((Cov s)⁻¹ *ᵥ (b' - Bobs s)) ≤ τ ^ 2 → noisyBoundary Bobs Cov τ s b' (vecMulVec b' b')) ∧
      (∀ (e : Vec3) (a : ℝ), (a • e) ⬝ᵥ ((Cov s)⁻¹ *ᵥ (a • e)) ≤ τ ^ 2 →
        noisyBoundary Bobs Cov τ s (Bobs s) (vecMulVec (Bobs s) (Bobs s) + a ^ 2 • vecMulVec e e)) ∧
      ∀ b q, noisyBoundary Bobs Cov τ s b q →
        (q - vecMulVec b b).PosSemidef ∧ (q - vecMulVec b b).trace ≤ τ ^ 2 * (Cov s).trace := by sorry
section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
/-- **Theorem 4 (1)**, equation (16) with its remainder: the error of `ĝ_k` is the linear part `J_H ε_H + J_z ε_z` and
a remainder that is a sum of products `ε_H ε_z` and `ε_z ε_z`. -/
theorem noise_expansion (dA : ℝ) (w : κ → ι → Fin 2 → ℝ) (G : Fin 2 → Matrix ι ι ℝ) (BH εH : ι → Fin 2 → ℝ) (Bz εz : ι → ℝ)
    (k : κ) :
    gHat dA (w k) G (BH + εH) (Bz + εz) - gHat dA (w k) G BH Bz =
      (noiseJH dA w Bz *ᵥ fun a => εH a.1 a.2) k + (noiseJz dA w G BH Bz *ᵥ εz) k +
        dA / (4 * π) * ∑ j, (∑ c, w k j c * (εH j c - (G c *ᵥ εz) j)) * εz j := by sorry
end
section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
/-- **Theorem 4 (1)**, the covariance. Let the noise have mean zero and be uncorrelated within `ε_H` and within `ε_z`,
with the deviations `σ_H`, `σ_z`, and let `C_Hz` be the covariance of `ε_H` with `ε_z`. Then the linear part has the
covariance `Σ_g + J_H C_Hz J_zᵀ + J_z C_Hzᵀ J_Hᵀ`. For independent noise `C_Hz = 0`, and it is `Σ_g`. -/
theorem noise_covariance (JH : Matrix κ (ι × Fin 2) ℝ) (Jz : Matrix κ ι ℝ) {σH : ι × Fin 2 → ℝ} {σz : ι → ℝ}
    {CHz : Matrix (ι × Fin 2) ι ℝ} {εH : ι × Fin 2 → Ω → ℝ} {εz : ι → Ω → ℝ} (hH : ∀ a, MemLp (εH a) 2 P)
    (hz : ∀ j, MemLp (εz j) 2 P) (mH : ∀ a, ∫ ω, εH a ω ∂P = 0) (mz : ∀ j, ∫ ω, εz j ω ∂P = 0)
    (cH : ∀ a b, ∫ ω, εH a ω * εH b ω ∂P = if a = b then σH a ^ 2 else 0)
    (cz : ∀ i j, ∫ ω, εz i ω * εz j ω ∂P = if i = j then σz i ^ 2 else 0)
    (cc : ∀ a j, ∫ ω, εH a ω * εz j ω ∂P = CHz a j) (k l : κ) :
    ∫ ω, ((JH *ᵥ fun a => εH a ω) k + (Jz *ᵥ fun j => εz j ω) k) *
        ((JH *ᵥ fun a => εH a ω) l + (Jz *ᵥ fun j => εz j ω) l) ∂P =
      (noiseCov JH Jz σH σz + (JH * CHz * Jzᵀ + Jz * CHzᵀ * JHᵀ)) k l := by sorry
/-- **Theorem 4 (1) (i).** The integral of a horizontal test field over `Σ₀` is zero. So if the products of `ε_H` with
`ε_z` are integrable and their mean values `c₀`, which are covariances for errors with mean zero, are the same at
almost all points of `Σ₀`, the term `∫ (w · ε_H) ε_z` has the mean zero. -/
theorem uniform_covariance_cancels (C : Cutout) {ψ : Vec3 → ℝ} (hψ : C.IsTest ψ) :
    (∀ i, ∫ s in C.base, testField ψ (photo s) i = 0) ∧
      ∀ (εH : Ω → (Fin 2 → ℝ) → Vec3) (εz : Ω → (Fin 2 → ℝ) → ℝ) (c₀ : Vec3),
        (∀ i, Integrable (fun x : Ω × (Fin 2 → ℝ) => εH x.1 x.2 i * εz x.1 x.2) (P.prod (volume.restrict C.base))) →
        (∀ᵐ s ∂volume.restrict C.base, ∀ i, ∫ ω, εH ω s i * εz ω s ∂P = c₀ i) →
        ∫ ω, (∫ s in C.base, (testField ψ (photo s) ⬝ᵥ εH ω s) * εz ω s) ∂P = 0 := by sorry
/-- **Theorem 4 (1) (ii)**, for second moments, which are variances and covariances if the errors have mean zero. The
matrices of the second moments of `ε_H` and of `ε_z` are diagonal, so for mean zero the errors are uncorrelated within
`ε_H` and within `ε_z`. For a direction `c` let `V_H`, `V_z` be the second moments of the projected horizontal and
vertical errors, `q = V_z/V_H`, and, for positive `V_H` and `V_z`, `ρ_c` their normalized mixed moment, the correlation
for mean zero. Then the cross term changes the second moment by the fraction `2 |ρ_c| √q/(1 + q) ≤ |ρ_c| ≤ 1`. It
vanishes if `V_H = 0` or `V_z = 0`. Let `ρ ≥ 0`. If only `ε_x` and `ε_z` in the same pixel have a mixed moment, of
absolute value at most `ρ |σ_x σ_z|`, then `|ρ_c| ≤ ρ` for positive `V_H` and `V_z`. -/
theorem cross_covariance_bound (JH : Matrix κ (ι × Fin 2) ℝ) (Jz : Matrix κ ι ℝ) {σH : ι × Fin 2 → ℝ} {σz : ι → ℝ}
    {CHz : Matrix (ι × Fin 2) ι ℝ} {εH : ι × Fin 2 → Ω → ℝ} {εz : ι → Ω → ℝ} (hH : ∀ a, MemLp (εH a) 2 P)
    (hz : ∀ j, MemLp (εz j) 2 P) (cH : ∀ a b, ∫ ω, εH a ω * εH b ω ∂P = if a = b then σH a ^ 2 else 0)
    (cz : ∀ i j, ∫ ω, εz i ω * εz j ω ∂P = if i = j then σz i ^ 2 else 0)
    (cc : ∀ a j, ∫ ω, εH a ω * εz j ω ∂P = CHz a j) (c : κ → ℝ) :
    let VH := c ⬝ᵥ ((JH * diagonal (fun a => σH a ^ 2) * JHᵀ) *ᵥ c)
    let Vz := c ⬝ᵥ ((Jz * diagonal (fun j => σz j ^ 2) * Jzᵀ) *ᵥ c)
    let X := c ⬝ᵥ ((JH * CHz * Jzᵀ + Jz * CHzᵀ * JHᵀ) *ᵥ c)
    let ρ := c ⬝ᵥ ((JH * CHz * Jzᵀ) *ᵥ c) / √(VH * Vz)
    (VH = 0 ∨ Vz = 0 → X = 0) ∧ (0 < VH → 0 < Vz → |X| / (VH + Vz) = 2 * |ρ| * √(Vz / VH) / (1 + Vz / VH) ∧
        2 * |ρ| * √(Vz / VH) / (1 + Vz / VH) ≤ |ρ| ∧ |ρ| ≤ 1) ∧
      ∀ ρ₀ : ℝ, 0 ≤ ρ₀ → (∀ a j, a ≠ (j, 0) → CHz a j = 0) → (∀ j, |CHz (j, 0) j| ≤ ρ₀ * (|σH (j, 0)| * |σz j|)) →
        0 < VH → 0 < Vz → |ρ| ≤ ρ₀ := by sorry
/-- **Theorem 4 (1) (ii)**, a bound for all directions, for positive deviations `σ_H`, `σ_z`: if `M ≥ 0` bounds the
operator norm of the whitened covariance `C_Hz(a, j)/(σ_H(a) σ_z(j))`, then the correlation `ρ_c` of the projected
errors satisfies `|ρ_c| ≤ M` in every direction `c` in which both projected variances are positive. -/
theorem correlation_le_opNorm (JH : Matrix κ (ι × Fin 2) ℝ) (Jz : Matrix κ ι ℝ) {σH : ι × Fin 2 → ℝ} {σz : ι → ℝ}
    (hH : ∀ a, 0 < σH a) (hz : ∀ j, 0 < σz j) (CHz : Matrix (ι × Fin 2) ι ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (x : ι × Fin 2 → ℝ) (y : ι → ℝ), |∑ a, ∑ j, x a * (CHz a j / (σH a * σz j)) * y j| ≤ M * √(x ⬝ᵥ x) * √(y ⬝ᵥ y))
    (c : κ → ℝ) (hVH : 0 < c ⬝ᵥ ((JH * diagonal (fun a => σH a ^ 2) * JHᵀ) *ᵥ c))
    (hVz : 0 < c ⬝ᵥ ((Jz * diagonal (fun j => σz j ^ 2) * Jzᵀ) *ᵥ c)) :
    |c ⬝ᵥ ((JH * CHz * Jzᵀ) *ᵥ c) / √((c ⬝ᵥ ((JH * diagonal (fun a => σH a ^ 2) * JHᵀ) *ᵥ c)) *
        (c ⬝ᵥ ((Jz * diagonal (fun j => σz j ^ 2) * Jzᵀ) *ᵥ c)))| ≤ M := by sorry
/-- **Theorem 4 (1) (ii)**, bounds for the single components are not enough: there are errors of variance `1` in one
pixel, with a joint covariance matrix that is positive semidefinite, such that each horizontal error has a correlation
of at most `1/√2` with the vertical one, but in some direction the correlation of the projected errors is `1`. An
example is `ε_z = (ε_x + ε_y)/√2` with uncorrelated `ε_x`, `ε_y`. -/
theorem correlation_components_not_enough :
    ∃ (CHz : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ) (JH : Matrix (Fin 1) (Fin 1 × Fin 2) ℝ) (Jz : Matrix (Fin 1) (Fin 1) ℝ)
      (c : Fin 1 → ℝ),
      (∀ a j, |CHz a j| ≤ 1 / √2) ∧ (fromBlocks 1 CHz CHzᵀ 1).PosSemidef ∧
        c ⬝ᵥ ((JH * CHz * Jzᵀ) *ᵥ c) / √((c ⬝ᵥ ((JH * JHᵀ) *ᵥ c)) * (c ⬝ᵥ ((Jz * Jzᵀ) *ᵥ c))) = 1 := by sorry
end
section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
/-- **Theorem 4 (2)**, the rank. If the test fields are products of `N_xy` horizontal fields and of at least one vertical
function with the value `1` on the photosphere, their values on the pixels do not depend on the vertical function, and the rank
of `Σ_g` is at most `N_xy`, and at most the number `K` of test fields. -/
theorem noiseCov_rank {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty β] (dA : ℝ)
    (w : α → ι → Fin 2 → ℝ) (f : β → ℝ) (hf : ∀ m, f m = 1) (G : Fin 2 → Matrix ι ι ℝ) (BH : ι → Fin 2 → ℝ) (Bz : ι → ℝ)
    (σH : ι × Fin 2 → ℝ) (σz : ι → ℝ) :
    let W : α × β → ι → Fin 2 → ℝ := fun k j c => f k.2 * w k.1 j c
    (noiseCov (noiseJH dA W Bz) (noiseJz dA W G BH Bz) σH σz).rank ≤ Fintype.card α ∧
      Fintype.card α ≤ Fintype.card (α × β) := by sorry
/-- **Theorem 4 (2)**, the whitened statistic: for `Σ ≠ 0` and `ĝ` in the range of `Σ`, `Z_raw` is the length of `Σ^{+/2} ĝ`. -/
theorem zRaw_eq {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) (h0 : Cov ≠ 0) {g : κ → ℝ} (hg : ∃ c, g = Cov *ᵥ c) :
    zRaw Cov g = √((pinvSqrt Cov *ᵥ g) ⬝ᵥ (pinvSqrt Cov *ᵥ g)) := by sorry
end
section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
/-- **Theorem 4 (2)**, the model: for independent Gaussian errors with mean zero of the horizontal and the vertical
field in all pixels, the linear part of the error of `ĝ` is Gaussian with mean zero and the covariance `Σ_g`. -/
theorem linear_noise_law (JH : Matrix κ (ι × Fin 2) ℝ) (Jz : Matrix κ ι ℝ) {σH : ι × Fin 2 → ℝ} {σz : ι → ℝ}
    {ε : (ι × Fin 2) ⊕ ι → Ω → ℝ} (hm : ∀ a, Measurable (ε a)) (hi : ProbabilityTheory.iIndepFun ε P)
    (hH : ∀ a, P.map (ε (.inl a)) = ProbabilityTheory.gaussianReal 0 (σH a ^ 2).toNNReal)
    (hz : ∀ j, P.map (ε (.inr j)) = ProbabilityTheory.gaussianReal 0 (σz j ^ 2).toNNReal) :
    (noiseCov JH Jz σH σz).PosSemidef ∧
      P.map (fun ω => WithLp.toLp 2 (JH *ᵥ (fun a => ε (.inl a) ω) + Jz *ᵥ fun j => ε (.inr j) ω)) =
        ProbabilityTheory.multivariateGaussian 0 (noiseCov JH Jz σH σz) := by sorry
/-- **Theorem 4 (2)**, the threshold. Let `ĝ` be Gaussian with mean zero and a covariance `Σ ≠ 0` of rank `r`. Then `ĝ`
is almost surely in the range of `Σ`, `Z_raw` has the law `χ_r` of the length of a standard Gaussian vector in `ℝ^r`,
and for `z ≥ 0`: `P(Z_raw ≥ √r + z) ≤ exp(-z²/2)`, `P(Z_raw - √K ≥ z) ≤ exp(-z²/2)`, and the probability that
`I_eff(c; z) > 0` for at least one direction `c` is at most `exp(-z²/2)`. -/
theorem gaussian_guard {Cov : Matrix κ κ ℝ} (hC : Cov.PosSemidef) (h0 : Cov ≠ 0) {g : Ω → κ → ℝ} (hm : Measurable g)
    (hg : P.map (fun ω => WithLp.toLp 2 (g ω)) = ProbabilityTheory.multivariateGaussian 0 Cov) {z : ℝ} (hz : 0 ≤ z) :
    (∀ᵐ ω ∂P, ∃ c, g ω = Cov *ᵥ c) ∧
      P.map (fun ω => zRaw Cov (g ω)) = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin Cov.rank))).map norm ∧
      P {ω | √Cov.rank + z ≤ zRaw Cov (g ω)} ≤ ENNReal.ofReal (rexp (-z ^ 2 / 2)) ∧
      P {ω | z ≤ zRaw Cov (g ω) - √(Fintype.card κ)} ≤ ENNReal.ofReal (rexp (-z ^ 2 / 2)) ∧
      P {ω | ∃ c, 0 < guarded Cov (g ω) z c} ≤ ENNReal.ofReal (rexp (-z ^ 2 / 2)) := by sorry
/-- **Theorem 4 (2)**, with a signal: the length of a Gaussian vector in `ℝ^r` with identity covariance and any mean
`μ`, the law `χ_r(μ)`, has a standard deviation of at most `1`. -/
theorem chi_deviation_le (r : ℕ) (μ : EuclideanSpace ℝ (Fin r)) :
    √(ProbabilityTheory.variance (fun x => ‖μ + x‖) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin r)))) ≤ 1 := by sorry
/-- **Theorem 4 (3).** Let the residual `b̃_H` be noise: independent Gaussian errors with mean zero in all pixels, for
any given vertical field `B_z`. A field equal to the potential field of the cutout, measured without error in `B_z`, is
such a case. If the coefficients `ĉ` are a measurable function of the errors on the pixels in `E`, and the deviation on
the other pixels is almost surely positive, then `Z_oos = I_o(ĉ)/σ_o(ĉ)` is a standard Gaussian. -/
theorem split_standard_gaussian (dA : ℝ) (w : κ → ι → Fin 2 → ℝ) (Bz : ι → ℝ) (E : Finset ι) {σH : ι × Fin 2 → ℝ}
    {ε : ι × Fin 2 → Ω → ℝ} (hm : ∀ a, Measurable (ε a)) (hi : ProbabilityTheory.iIndepFun ε P)
    (hε : ∀ a, P.map (ε a) = ProbabilityTheory.gaussianReal 0 (σH a ^ 2).toNNReal) {c : (E × Fin 2 → ℝ) → κ → ℝ}
    (hc : Measurable c) (hσ : ∀ᵐ ω ∂P, 0 < splitDeviation dA w Bz Eᶜ σH (c fun a => ε (a.1, a.2) ω)) :
    P.map (fun ω => splitValue dA w Bz Eᶜ (fun a => ε a ω) (c fun a => ε (a.1, a.2) ω) /
        splitDeviation dA w Bz Eᶜ σH (c fun a => ε (a.1, a.2) ω)) = ProbabilityTheory.gaussianReal 0 1 := by sorry
end
end SolarMHSVirial
