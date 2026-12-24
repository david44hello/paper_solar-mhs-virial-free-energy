-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SolarMHSVirial.Main.Pixels

public section

/-!
# Lemma 0 (3): many pixels
-/

namespace SolarMHSVirial

open Matrix Real MeasureTheory Set Filter Topology

namespace PixelArray

/-- Two intervals of length `Δ` around different points of a grid with the step `Δ` meet at most in one point. -/
theorem grid_meet {Δ : ℝ} (hΔ : 0 < Δ) (c : ℝ) {m n : ℤ} (hmn : m ≠ n) :
    ∃ a : ℝ, ∀ t, c + m * Δ - Δ / 2 ≤ t → t ≤ c + m * Δ + Δ / 2 → c + n * Δ - Δ / 2 ≤ t → t ≤ c + n * Δ + Δ / 2 →
      t = a := by
  rcases lt_or_gt_of_ne hmn with h | h
  · refine ⟨c + m * Δ + Δ / 2, fun t _ h2 h3 _ => le_antisymm h2 ?_⟩
    have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hΔ.le]
  · refine ⟨c + n * Δ + Δ / 2, fun t h1 _ _ h4 => le_antisymm h4 ?_⟩
    have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' hΔ.le]

/-- A coordinate line has measure zero in the plane. -/
theorem line_null (i : Fin 2) (a : ℝ) : volume {s : Fin 2 → ℝ | s i = a} = 0 :=
  Measure.pi_hyperplane (fun _ : Fin 2 => (volume : Measure ℝ)) i a

theorem mem_pixel {xj yk Δx Δy : ℝ} {s : Fin 2 → ℝ} (hs : s ∈ pixel xj yk Δx Δy) :
    (xj - Δx / 2 ≤ s 0 ∧ s 0 ≤ xj + Δx / 2) ∧ yk - Δy / 2 ≤ s 1 ∧ s 1 ≤ yk + Δy / 2 := by
  simp only [pixel, mem_Icc, Pi.le_def, Fin.forall_fin_two, cons_val_zero, cons_val_one] at hs
  exact ⟨⟨hs.1.1, hs.2.1⟩, hs.1.2, hs.2.2⟩

/-- Different pixels of a grid overlap in a set of measure zero. -/
theorem pixel_aedisjoint {Δx Δy : ℝ} (hx : 0 < Δx) (hy : 0 < Δy) (x₀ y₀ : ℝ) {q p : ℤ × ℤ} (hqp : q ≠ p) :
    AEDisjoint volume (pixel (x₀ + q.1 * Δx) (y₀ + q.2 * Δy) Δx Δy) (pixel (x₀ + p.1 * Δx) (y₀ + p.2 * Δy) Δx Δy) := by
  by_cases h : q.1 = p.1
  · have h2 : q.2 ≠ p.2 := fun h2 => hqp (Prod.ext h h2)
    obtain ⟨a, ha⟩ := grid_meet hy y₀ h2
    refine measure_mono_null (fun s hs => ?_) (line_null 1 a)
    have h3 := mem_pixel hs.1
    have h4 := mem_pixel hs.2
    exact ha _ h3.2.1 h3.2.2 h4.2.1 h4.2.2
  · obtain ⟨a, ha⟩ := grid_meet hx x₀ h
    refine measure_mono_null (fun s hs => ?_) (line_null 0 a)
    have h3 := mem_pixel hs.1
    have h4 := mem_pixel hs.2
    exact ha _ h3.1.1 h3.1.2 h4.1.1 h4.1.2

/-- The integral over a finite union of sets that overlap in sets of measure zero. -/
theorem integral_biUnion_ae {X ι E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Finset ι) {S : ι → Set X} (hS : ∀ i ∈ J, MeasurableSet (S i))
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → AEDisjoint μ (S i) (S j)) {g : X → E} (hg : ∀ i ∈ J, IntegrableOn g (S i) μ) :
    ∫ s in ⋃ i ∈ J, S i, g s ∂μ = ∑ i ∈ J, ∫ s in S i, g s ∂μ := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    have hJ : ∀ i ∈ J, i ∈ insert a J := fun i hi => Finset.mem_insert_of_mem hi
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      setIntegral_union₀ ?_ (Finset.measurableSet_biUnion J fun i hi => hS i (hJ i hi)).nullMeasurableSet
        (hg a (Finset.mem_insert_self a J)) (integrableOn_finset_iUnion.2 fun i hi => hg i (hJ i hi)),
      ih (fun i hi => hS i (hJ i hi)) (fun i hi j hj => hd i (hJ i hi) j (hJ j hj)) fun i hi => hg i (hJ i hi)]
    rw [AEDisjoint, inter_iUnion₂]
    refine (measure_biUnion_null_iff J.countable_toSet).2 fun i hi => ?_
    exact hd a (Finset.mem_insert_self a J) i (hJ i hi) fun h => ha (h ▸ hi)

/-- The potential field of a finite union of patches that overlap in sets of measure zero is the sum of their potential fields. -/
theorem potFieldOn_biUnion {ι : Type*} (J : Finset ι) {S : ι → Set (Fin 2 → ℝ)} (hS : ∀ i ∈ J, MeasurableSet (S i))
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → AEDisjoint volume (S i) (S j)) {f : (Fin 2 → ℝ) → ℝ}
    (hf : ∀ i ∈ J, IntegrableOn f (S i)) {r : Vec3} (hr : 0 < r 2) :
    potFieldOn (⋃ i ∈ J, S i) f r = ∑ i ∈ J, potFieldOn (S i) f r := by
  simp only [PotentialField.potential_eq]
  rw [integral_biUnion_ae J hS hd fun i hi => PotentialField.kernelIntegrable (hf i hi) hr, Finset.smul_sum]

/-- The potential field depends only on the values of the vertical field almost everywhere on the patch. -/
theorem potFieldOn_congr {U : Set (Fin 2 → ℝ)} {f g : (Fin 2 → ℝ) → ℝ} (h : ∀ᵐ s ∂volume.restrict U, f s = g s) (r : Vec3) :
    potFieldOn U f r = potFieldOn U g r := by
  unfold potFieldOn
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with s hs
  rw [hs]

end PixelArray

/-- **Lemma 0 (3)**, equation (5) for pixel data: if the vertical field has the constant value `β q` on every pixel `q` of a finite part `J` of a grid, then at every height `z > 0` the potential field of these pixels is the sum of the kernels with the weights `β q`. -/
theorem pixel_array {Δx Δy : ℝ} (hx : 0 < Δx) (hy : 0 < Δy) (x₀ y₀ : ℝ) (J : Finset (ℤ × ℤ)) (β : ℤ × ℤ → ℝ)
    {f : (Fin 2 → ℝ) → ℝ}
    (hf : ∀ q ∈ J, ∀ᵐ s ∂volume.restrict (pixel (x₀ + q.1 * Δx) (y₀ + q.2 * Δy) Δx Δy), f s = β q) (x y : ℝ) {z : ℝ}
    (hz : 0 < z) :
    let u := fun q : ℤ × ℤ => x - (x₀ + q.1 * Δx)
    let v := fun q : ℤ × ℤ => y - (y₀ + q.2 * Δy)
    potFieldOn (⋃ q ∈ J, pixel (x₀ + q.1 * Δx) (y₀ + q.2 * Δy) Δx Δy) f ![x, y, z] =
      ∑ q ∈ J, β q • ![Gx (u q - Δx / 2) (u q + Δx / 2) (v q - Δy / 2) (v q + Δy / 2) z,
        Gy (u q - Δx / 2) (u q + Δx / 2) (v q - Δy / 2) (v q + Δy / 2) z,
        Gz (u q - Δx / 2) (u q + Δx / 2) (v q - Δy / 2) (v q + Δy / 2) z] := by
  intro u v
  have hint : ∀ q ∈ J, IntegrableOn f (pixel (x₀ + q.1 * Δx) (y₀ + q.2 * Δy) Δx Δy) := fun q hq =>
    (integrableOn_const (Pixels.pixel_isCompact _ _ Δx Δy).measure_lt_top.ne (C := β q)).congr
      ((hf q hq).mono fun _ hs => hs.symm)
  rw [PixelArray.potFieldOn_biUnion J (S := fun q : ℤ × ℤ => pixel (x₀ + q.1 * Δx) (y₀ + q.2 * Δy) Δx Δy)
    (fun _ _ => measurableSet_Icc)
    (fun q _ p _ hqp => PixelArray.pixel_aedisjoint hx hy x₀ y₀ hqp) hint (by simpa using hz)]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [PixelArray.potFieldOn_congr (g := fun _ => β q) (hf q hq)]
  exact pixel_field hx hy _ _ (β q) x y hz

end SolarMHSVirial
