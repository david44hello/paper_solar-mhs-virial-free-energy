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
noncomputable def liftedStress (Q : Mat3) : Mat3 :=
  (1 / (4 * π)) • (Q - ((1 / 2 : ℝ) * Q.trace) • (1 : Mat3))

/-- Effective pressure tensor `P_eff(R) = (1/4π)(½ Tr(R) I₃ − R)` (Corollary 3A). -/
noncomputable def effPressure (R : Mat3) : Mat3 :=
  (1 / (4 * π)) • (((1 / 2 : ℝ) * R.trace) • (1 : Mat3) - R)

/-- Frobenius contraction `A : S = Σᵢⱼ Aᵢⱼ Sᵢⱼ`. -/
def frob (A S : Mat3) : ℝ := ∑ i, ∑ j, A i j * S i j

/-- Partial derivative `∂ⱼ Fᵢ` at `x` of a field `F : ℝ³ → ℝ³`. -/
noncomputable def pd (F : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) : ℝ :=
  fderiv ℝ F x (Pi.single j 1) i

/-- Divergence `∇·F = Σⱼ ∂ⱼ Fⱼ` at `x`. -/
noncomputable def div (F : Vec3 → Vec3) (x : Vec3) : ℝ := ∑ j, pd F x j j

/-- Curl `∇×F` at `x`. -/
noncomputable def curl (F : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  ![pd F x 2 1 - pd F x 1 2, pd F x 0 2 - pd F x 2 0, pd F x 1 0 - pd F x 0 1]

/-- Row divergence `(∇·M)ᵢ = Σⱼ ∂ⱼ Mᵢⱼ` at `x` of a matrix field `M : ℝ³ → Mat3`. -/
noncomputable def divMat (M : Vec3 → Mat3) (x : Vec3) : Vec3 :=
  fun i => ∑ j, fderiv ℝ (fun y => M y i j) x (Pi.single j 1)

/-- Strain-rate tensor `S_w = ½(∇w + ∇wᵀ)` at `x`. -/
noncomputable def symJac (w : Vec3 → Vec3) (x : Vec3) : Mat3 :=
  fun i j => (pd w x i j + pd w x j i) / 2

/-- The `4 × 4` augmented moment matrix `[[Q, B], [Bᵀ, 1]]` (Theorem 3). -/
def momentMatrix (Q : Mat3) (B : Vec3) : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  fromBlocks Q (replicateCol (Fin 1) B) (replicateRow (Fin 1) B) 1

/-- The `4 × 4` Schur block `[[A, q], [qᵀ, t]]` of the linear matrix inequality (11). -/
def schurBlock (A : Mat3) (q : Vec3) (t : ℝ) : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  fromBlocks A (replicateCol (Fin 1) q) (replicateRow (Fin 1) q) (fun _ _ => t)

/-- The closed-form quadratic lower bound of equation (8):
`((√(C₁² + 4 C₂ |I|) − C₁) / (2 C₂))²`. -/
noncomputable def closedFormLB (C1 C2 I : ℝ) : ℝ :=
  ((Real.sqrt (C1 ^ 2 + 4 * C2 * |I|) - C1) / (2 * C2)) ^ 2

/-- The arcade bound of equation (9): `W²/(4 E_pot)` if `W ≤ 2 E_pot`, else `W − E_pot`. It is used for `E_pot > 0`. -/
noncomputable def arcadeLB (W Epot : ℝ) : ℝ :=
  if W ≤ 2 * Epot then W ^ 2 / (4 * Epot) else W - Epot

/-- Spherical Bessel function `j₁(u) = sin u / u² − cos u / u`. -/
noncomputable def sj1 (u : ℝ) : ℝ := Real.sin u / u ^ 2 - Real.cos u / u

/-- Spherical Bessel function `j₂(u) = (3/u³ − 1/u) sin u − 3 cos u / u²`. -/
noncomputable def sj2 (u : ℝ) : ℝ := (3 / u ^ 3 - 1 / u) * Real.sin u - 3 * Real.cos u / u ^ 2

/-- The cavity profile of equation (6): `Φ(r) = (4π c₀ R⁴/u²)(r j₁(u r/R)/(R j₁(u)) − r²/R²)`. -/
noncomputable def cavityProfile (c0 R u : ℝ) (r : ℝ) : ℝ :=
  4 * π * c0 * R ^ 4 / u ^ 2 * (r * sj1 (u * r / R) / (R * sj1 u) - r ^ 2 / R ^ 2)

/-- Kernel `G_x(u₁, u₂; v₁, v₂; z)` of equation (5) in closed form. -/
noncomputable def Gx (u1 u2 v1 v2 z : ℝ) : ℝ :=
  (1 / (2 * π)) *
    ((arsinh (v2 / Real.sqrt (u1 ^ 2 + z ^ 2)) - arsinh (v2 / Real.sqrt (u2 ^ 2 + z ^ 2))) -
      (arsinh (v1 / Real.sqrt (u1 ^ 2 + z ^ 2)) - arsinh (v1 / Real.sqrt (u2 ^ 2 + z ^ 2))))

/-- Kernel `G_y(u₁, u₂; v₁, v₂; z)` of equation (5) in closed form. -/
noncomputable def Gy (u1 u2 v1 v2 z : ℝ) : ℝ :=
  (1 / (2 * π)) *
    ((arsinh (u2 / Real.sqrt (v1 ^ 2 + z ^ 2)) - arsinh (u2 / Real.sqrt (v2 ^ 2 + z ^ 2))) -
      (arsinh (u1 / Real.sqrt (v1 ^ 2 + z ^ 2)) - arsinh (u1 / Real.sqrt (v2 ^ 2 + z ^ 2))))

/-- The corner function `arctan(u v / (z √(u² + v² + z²)))` of `G_z`. -/
noncomputable def gzCorner (u v z : ℝ) : ℝ :=
  Real.arctan (u * v / (z * Real.sqrt (u ^ 2 + v ^ 2 + z ^ 2)))

/-- Kernel `G_z(u₁, u₂; v₁, v₂; z)` of equation (5) in closed form (double difference of corners). -/
noncomputable def Gz (u1 u2 v1 v2 z : ℝ) : ℝ :=
  (1 / (2 * π)) *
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

end SolarMHSVirial
