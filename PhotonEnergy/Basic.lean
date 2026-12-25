import Mathlib

/-!
# Photon energy in the Poincaré patch of de Sitter space

Algebraic and order-theoretic core of the energy identity for Maxwell fields
on the Poincaré patch of de Sitter space, in the conformally flat frame.
Vectors of `ℝ³` are written by their three Cartesian components.
-/

namespace PhotonEnergy

/-- Dot product of two vectors of `ℝ³` given by components. -/
def dot (a1 a2 a3 b1 b2 b3 : ℝ) : ℝ := a1 * b1 + a2 * b2 + a3 * b3

/-- Energy density `ε = (|E|² + |B|²)/2`. -/
noncomputable def energy (E1 E2 E3 B1 B2 B3 : ℝ) : ℝ :=
  (dot E1 E2 E3 E1 E2 E3 + dot B1 B2 B3 B1 B2 B3) / 2

/-- Components of the Poynting vector `S = E × B`. -/
def S1 (E2 E3 B2 B3 : ℝ) : ℝ := E2 * B3 - E3 * B2
def S2 (E1 E3 B1 B3 : ℝ) : ℝ := E3 * B1 - E1 * B3
def S3 (E1 E2 B1 B2 : ℝ) : ℝ := E1 * B2 - E2 * B1

/-- Lagrange identity: `|E × B|² = |E|²|B|² - (E·B)²`. -/
theorem lagrange (E1 E2 E3 B1 B2 B3 : ℝ) :
    S1 E2 E3 B2 B3 ^ 2 + S2 E1 E3 B1 B3 ^ 2 + S3 E1 E2 B1 B2 ^ 2
      = dot E1 E2 E3 E1 E2 E3 * dot B1 B2 B3 B1 B2 B3 - dot E1 E2 E3 B1 B2 B3 ^ 2 := by
  unfold S1 S2 S3 dot; ring

theorem energy_nonneg (E1 E2 E3 B1 B2 B3 : ℝ) : 0 ≤ energy E1 E2 E3 B1 B2 B3 := by
  unfold energy dot; nlinarith [mul_self_nonneg E1, mul_self_nonneg E2, mul_self_nonneg E3, mul_self_nonneg B1, mul_self_nonneg B2, mul_self_nonneg B3]

/-- Dominant energy for the Maxwell field: `|S|² ≤ ε²`. -/
theorem poynting_sq_le (E1 E2 E3 B1 B2 B3 : ℝ) :
    S1 E2 E3 B2 B3 ^ 2 + S2 E1 E3 B1 B3 ^ 2 + S3 E1 E2 B1 B2 ^ 2
      ≤ energy E1 E2 E3 B1 B2 B3 ^ 2 := by
  rw [lagrange]
  unfold energy
  set a := dot E1 E2 E3 E1 E2 E3
  set b := dot B1 B2 B3 B1 B2 B3
  have h1 : 0 ≤ dot E1 E2 E3 B1 B2 B3 ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg (a - b)]

/-- Cauchy–Schwarz in `ℝ³`. -/
theorem cauchy_schwarz (a1 a2 a3 b1 b2 b3 : ℝ) :
    dot a1 a2 a3 b1 b2 b3 ^ 2 ≤ dot a1 a2 a3 a1 a2 a3 * dot b1 b2 b3 b1 b2 b3 := by
  unfold dot
  nlinarith [sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1),
    sq_nonneg (a2 * b3 - a3 * b2)]

/-- `|x · S| ≤ |x| ε` in squared form. -/
theorem xS_sq_le (x1 x2 x3 E1 E2 E3 B1 B2 B3 : ℝ) :
    dot x1 x2 x3 (S1 E2 E3 B2 B3) (S2 E1 E3 B1 B3) (S3 E1 E2 B1 B2) ^ 2
      ≤ dot x1 x2 x3 x1 x2 x3 * energy E1 E2 E3 B1 B2 B3 ^ 2 := by
  have h := cauchy_schwarz x1 x2 x3 (S1 E2 E3 B2 B3) (S2 E1 E3 B1 B3) (S3 E1 E2 B1 B2)
  have hS := poynting_sq_le E1 E2 E3 B1 B2 B3
  have hx : 0 ≤ dot x1 x2 x3 x1 x2 x3 := by
    unfold dot; nlinarith [mul_self_nonneg x1, mul_self_nonneg x2, mul_self_nonneg x3]
  calc _ ≤ _ := h
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hx
      unfold dot; linarith

/-- Null directions: for a unit vector `n`, the flux `ε - n·S` is nonnegative. -/
theorem null_flux_nonneg (n1 n2 n3 E1 E2 E3 B1 B2 B3 : ℝ)
    (hn : dot n1 n2 n3 n1 n2 n3 = 1) :
    0 ≤ energy E1 E2 E3 B1 B2 B3
        - dot n1 n2 n3 (S1 E2 E3 B2 B3) (S2 E1 E3 B1 B3) (S3 E1 E2 B1 B2) := by
  have h := xS_sq_le n1 n2 n3 E1 E2 E3 B1 B2 B3
  rw [hn, one_mul] at h
  have he := energy_nonneg E1 E2 E3 B1 B2 B3
  have := abs_le_of_sq_le_sq' h he
  linarith [this.2]

/-- Killing energy density in region I is nonnegative:
if `η ≤ 0` and `|x|² ≤ η²` then `-η ε + x·S ≥ 0`. -/
theorem regionI_density_nonneg (η x1 x2 x3 E1 E2 E3 B1 B2 B3 : ℝ)
    (hη : η ≤ 0) (hx : dot x1 x2 x3 x1 x2 x3 ≤ η ^ 2) :
    0 ≤ -η * energy E1 E2 E3 B1 B2 B3
        + dot x1 x2 x3 (S1 E2 E3 B2 B3) (S2 E1 E3 B1 B3) (S3 E1 E2 B1 B2) := by
  have h := xS_sq_le x1 x2 x3 E1 E2 E3 B1 B2 B3
  have he := energy_nonneg E1 E2 E3 B1 B2 B3
  have h2 : dot x1 x2 x3 (S1 E2 E3 B2 B3) (S2 E1 E3 B1 B3) (S3 E1 E2 B1 B2) ^ 2
      ≤ (-η * energy E1 E2 E3 B1 B2 B3) ^ 2 := by
    calc _ ≤ _ := h
      _ ≤ η ^ 2 * energy E1 E2 E3 B1 B2 B3 ^ 2 :=
          mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = _ := by ring
  have hnn : 0 ≤ -η * energy E1 E2 E3 B1 B2 B3 := mul_nonneg (by linarith) he
  have := abs_le_of_sq_le_sq' h2 hnn
  linarith [this.1]

/-- In region II the Killing energy density can be negative: an incoming
plane wave at radius `r > -η` on the `z`-axis. -/
theorem regionII_negative (η r : ℝ) (h : -η < r) :
    -η * energy 1 0 0 0 (-1) 0 + dot 0 0 r (S1 0 0 (-1) 0) (S2 1 0 0 0) (S3 1 0 0 (-1)) < 0 := by
  unfold energy dot S1 S2 S3; norm_num; linarith

/-- The trace of the Maxwell stress equals the energy density; this is the
pointwise identity behind the conservation of `∫ x·S - η E`. -/
theorem stress_trace (E1 E2 E3 B1 B2 B3 : ℝ) :
    (energy E1 E2 E3 B1 B2 B3 - E1 ^ 2 - B1 ^ 2) + (energy E1 E2 E3 B1 B2 B3 - E2 ^ 2 - B2 ^ 2)
      + (energy E1 E2 E3 B1 B2 B3 - E3 ^ 2 - B3 ^ 2) = energy E1 E2 E3 B1 B2 B3 := by
  unfold energy dot; ring

/-- Near past null infinity of the flat frame, `η = v - r` and `x·S = -r ε`
for incoming radiation, so the density `-η ε + x·S` equals `-v ε`. -/
theorem asymptotic_weight (v r ε : ℝ) : -(v - r) * ε + r * (-ε) = -v * ε := by ring

/-- Retarded support: a point of region I (`|x_p| < -η_p`) sends its past light
cone to advanced times `v ≤ η_p + ω·x_p < 0` for every unit `ω`. -/
theorem advanced_time_neg (ηp p1 p2 p3 w1 w2 w3 : ℝ)
    (hw : dot w1 w2 w3 w1 w2 w3 = 1) (hI : dot p1 p2 p3 p1 p2 p3 < ηp ^ 2) (hη : ηp < 0) :
    ηp + dot w1 w2 w3 p1 p2 p3 < 0 := by
  have h := cauchy_schwarz w1 w2 w3 p1 p2 p3
  rw [hw, one_mul] at h
  have h2 : dot w1 w2 w3 p1 p2 p3 ^ 2 < (-ηp) ^ 2 := by nlinarith
  have := abs_lt_of_sq_lt_sq' h2 (by linarith)
  linarith [this.2]

/-- Weighted energy is nonnegative when the incoming radiation vanishes for `v > 0`
(integral form, any measure on `ℝ`). -/
theorem weighted_energy_nonneg (μ : MeasureTheory.Measure ℝ) (f : ℝ → ℝ)
    (hf : ∀ v, 0 < v → f v = 0) :
    0 ≤ ∫ v, (-v) * f v ^ 2 ∂μ := by
  apply MeasureTheory.integral_nonneg
  intro v
  by_cases hv : 0 < v
  · simp [hf v hv]
  · exact mul_nonneg (by linarith [not_lt.mp hv]) (sq_nonneg _)

/-- Finite form of the same statement. -/
theorem weighted_sum_nonneg {ι : Type*} (s : Finset ι) (v a : ι → ℝ)
    (h : ∀ k, 0 < v k → a k = 0) : 0 ≤ ∑ k ∈ s, (-v k) * a k ^ 2 := by
  apply Finset.sum_nonneg
  intro k _
  by_cases hv : 0 < v k
  · simp [h k hv]
  · exact mul_nonneg (by linarith [not_lt.mp hv]) (sq_nonneg _)

/-- The weighted energy is unbounded below once radiation enters at `v > 0`:
a pulse of amplitude `c` on `1 ≤ v ≤ 2` carries weighted energy `-(3/2) c²`. -/
theorem pulse_energy (c : ℝ) : ∫ v in (1:ℝ)..2, (-v) * c ^ 2 = -(3 / 2) * c ^ 2 := by
  simp [intervalIntegral.integral_mul_const, integral_id]
  norm_num

theorem unbounded_below (M : ℝ) : ∃ c : ℝ, ∫ v in (1:ℝ)..2, (-v) * c ^ 2 < -M := by
  refine ⟨Real.sqrt (|M| + 1), ?_⟩
  rw [pulse_energy, Real.sq_sqrt (by positivity)]
  have := le_abs_self M
  have := neg_abs_le M
  nlinarith [abs_nonneg M]

/-- The constraint at `I⁺`: if a plane average `(E, B)` with `E ⊥ ω`, `B ⊥ ω`
satisfies `E + ω × B = 0` for a unit vector `ω`, then `B = ω × E`, a purely
outgoing plane wave moving along `+ω`. -/
theorem outgoing_of_constraint (w1 w2 w3 E1 E2 E3 B1 B2 B3 : ℝ)
    (hw : dot w1 w2 w3 w1 w2 w3 = 1) (hB : dot w1 w2 w3 B1 B2 B3 = 0)
    (h1 : E1 + S1 w2 w3 B2 B3 = 0) (h2 : E2 + S2 w1 w3 B1 B3 = 0)
    (h3 : E3 + S3 w1 w2 B1 B2 = 0) :
    S1 w2 w3 E2 E3 = B1 ∧ S2 w1 w3 E1 E3 = B2 ∧ S3 w1 w2 E1 E2 = B3 := by
  unfold dot at hw hB
  unfold S1 S2 S3 at *
  have e1 : E1 = -(w2 * B3 - w3 * B2) := by linarith
  have e2 : E2 = -(w3 * B1 - w1 * B3) := by linarith
  have e3 : E3 = -(w1 * B2 - w2 * B1) := by linarith
  subst e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-w1) * hB + B1 * hw
  · linear_combination (-w2) * hB + B2 * hw
  · linear_combination (-w3) * hB + B3 * hw

/-- Photons in the flat slicing of de Sitter space, `a(t) = e^{H t}`:
the proper distance of a radial photon emitted at the origin at time `tₑ`
satisfies `1 + H R(t) = a(t)/a(tₑ)`. -/
theorem one_add_HR (H t te : ℝ) (hH : 0 < H) :
    1 + H * ((Real.exp (H * (t - te)) - 1) / H) = Real.exp (H * t) / Real.exp (H * te) := by
  rw [← Real.exp_sub, ← mul_sub]
  field_simp
  ring

/-- Conservation of the Killing energy of an outgoing photon:
`ω_c(t) (1 + H R(t)) = ωₑ` with `ω_c(t) = ωₑ a(tₑ)/a(t)` (cosmological redshift). -/
theorem killing_energy_conserved (H t te ωe : ℝ) (hH : 0 < H) :
    (ωe * Real.exp (H * te) / Real.exp (H * t)) * (1 + H * ((Real.exp (H * (t - te)) - 1) / H))
      = ωe := by
  rw [one_add_HR H t te hH]
  have h1 := Real.exp_pos (H * t)
  have h2 := Real.exp_pos (H * te)
  field_simp

/-- An incoming photon beyond the cosmological horizon (`H R > 1`) has
negative Killing energy `ω (1 - H R)`. -/
theorem incoming_negative (ω H R : ℝ) (hω : 0 < ω) (hR : 1 < H * R) :
    ω * (1 - H * R) < 0 := by
  nlinarith

end PhotonEnergy
