import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Seven pentagons with one cone-volume vector

Assumes five rational unit normals given by the half-angle tangents
`(0, 1/109, 56/85, -850/49, -33/16)`, in counterclockwise order with no two parallel.
Derives the cone-volume map and its Jacobian from the support-line vertices, a
Newton–Kantorovich contraction on `ℓ∞` boxes, and seven pairwise distinct strictly convex
pentagons with cone volumes `(9, 140, 88708, 11122, 21)` and nonsingular Jacobians, four with
positive and three with negative determinant.
Refutes uniqueness of strictly convex planar polygons with prescribed normals and cone
volumes, in a nonsymmetric configuration with exact rational normals.
-/

namespace Minimal.Geometry

open Finset Matrix
open scoped Matrix

section Planar

variable {K : Type*} [Field K]

/-- The planar cross product `a × b`. -/
def cross (a b : K × K) : K := a.1 * b.2 - a.2 * b.1

def dot (a b : K × K) : K := a.1 * b.1 + a.2 * b.2

/-- The cross product of consecutive normals, the sine of the turning angle. -/
def sine (u : Fin 5 → K × K) (i : Fin 5) : K := cross (u i) (u (i + 1))

/-- The intersection of the support lines `⟪x, u i⟫ = h i` and `⟪x, u (i+1)⟫ = h (i+1)`. -/
def vertex (u : Fin 5 → K × K) (h : Fin 5 → K) (i : Fin 5) : K × K :=
  ((h i * (u (i + 1)).2 - h (i + 1) * (u i).2) / sine u i,
    (h (i + 1) * (u i).1 - h i * (u (i + 1)).1) / sine u i)

/-- The signed length of edge `i`, from vertex `i - 1` to vertex `i` along support line `i`.
It is the Euclidean length only for unit normals with nonzero consecutive cross products. -/
def edgeLength (u : Fin 5 → K × K) (h : Fin 5 → K) (i : Fin 5) : K :=
  cross (u i) (vertex u h i - vertex u h (i - 1))

/-- The area of the triangle spanned by the origin and edge `i`. -/
def coneVolume (u : Fin 5 → K × K) (h : Fin 5 → K) (i : Fin 5) : K :=
  h i * edgeLength u h i / 2

/-- The linear map from support numbers to edge lengths, valid for unit normals with nonzero
consecutive cross products (`edgeLength_eq`). -/
def edgeMatrix (u : Fin 5 → K × K) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of fun i j =>
    if j = i + 1 then (sine u i)⁻¹
    else if j = i - 1 then (sine u (i - 1))⁻¹
    else if j = i then -cross (u (i - 1)) (u (i + 1)) / (sine u (i - 1) * sine u i)
    else 0

/-- Half the coordinatewise product of `h` and `L h`. -/
def quadMap {n : ℕ} (L : Matrix (Fin n) (Fin n) K) (h : Fin n → K) (i : Fin n) : K :=
  h i * (L *ᵥ h) i / 2

/-- The Jacobian matrix of `quadMap L` at `h`. -/
def quadJac {n : ℕ} (L : Matrix (Fin n) (Fin n) K) (h : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (h i * L i j + if i = j then (L *ᵥ h) i else 0) / 2

/-- The Jacobian matrix of the cone-volume map. It is the derivative of `coneVolume u` when the
normals are unit vectors with nonzero consecutive cross products (`coneVolume_hasFDerivAt`). -/
def coneVolumeJac (u : Fin 5 → K × K) (h : Fin 5 → K) : Matrix (Fin 5) (Fin 5) K :=
  quadJac (edgeMatrix u) h

/-- The unit vector with half-angle tangent `t`. -/
def unitNormal (t : K) : K × K := ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))

end Planar

/-- The normals `u` are unit vectors with consecutive support lines transverse in
counterclockwise order, and the pentagon with support numbers `h` contains the origin in its
interior, has five edges of positive length, and each vertex lies strictly inside the other
three half-planes. -/
def IsConvexPentagon (u : Fin 5 → ℝ × ℝ) (h : Fin 5 → ℝ) : Prop :=
  (∀ i, dot (u i) (u i) = 1) ∧ (∀ i, 0 < sine u i) ∧
    (∀ i, 0 < h i) ∧ (∀ i, 0 < edgeLength u h i) ∧
    ∀ i n, n ≠ i → n ≠ i + 1 → dot (u n) (vertex u h i) < h n

/-! ## The rational certificate -/

def tangents : Fin 5 → ℚ := ![0, 1 / 109, 56 / 85, -850 / 49, -33 / 16]

def normalsQ (i : Fin 5) : ℚ × ℚ := unitNormal (tangents i)

/-- The target cone volumes divided by `200000`. -/
def targetQ (i : Fin 5) : ℚ := ![9, 140, 88708, 11122, 21] i / 200000

def centerNums : Fin 7 → Fin 5 → ℕ :=
  ![![359965154, 458233238223, 23209113006265, 417615891836, 36068195418],
    ![2924167837, 5056848755, 25341263715987, 343817553842, 2323376130093],
    ![14190433938, 25592653998, 5562588348518, 13218209130085, 1124943896],
    ![65487552453, 4493540522, 25368300608011, 338250037433, 2676999307698],
    ![2069792601, 81791024658, 5553394557417, 13188601567271, 1128402207],
    ![317916872, 462024641822, 23398792016845, 367015367221, 2468369742053],
    ![8494791012, 27782350367, 5562229532787, 13217055626704, 1125479396]]

/-- Box centers for the seven pentagons. -/
def centersQ (k : Fin 7) (i : Fin 5) : ℚ := centerNums k i / 10 ^ 13

def approxInvNums : Fin 7 → Fin 5 → Fin 5 → ℤ :=
  ![![![80, 0, 0, 0, 0], ![74, -74, 6, -6, 6], ![-306, 306, 299, -303, 311],
      ![6, -6, -5, 81, -83], ![-7, 0, 0, -7, 3487]],
    ![![680, -4, 0, -1, 5], ![-7, 73, 0, 0, 0], ![302, -325, 319, -262, -268],
      ![-62, 4, -4, 59, 60], ![3847, 3, -25, 409, -3797]],
    ![![-5081, 968, -1, -1, 6], ![1746, 160, 0, 0, -2], ![-286, -26, 54, 73, -72],
      ![-920, -85, 173, -188, 189], ![0, 0, 0, 0, 107]],
    ![![-681, 79, -1, 12, -94], ![5, 64, 0, 0, 1], ![-287, -253, 318, -254, -266],
      ![60, -4, -3, 57, 59], ![-3848, 470, -28, 469, -3848]],
    ![![453, 18, 0, 0, 0], ![722, -686, 2, 2, -2], ![-118, 112, 53, 72, -72],
      ![-380, 361, 172, -190, 191], ![0, 0, 0, 0, 107]],
    ![![71, 0, 0, 0, 0], ![66, -74, 6, -5, -5], ![-240, 299, 293, -234, -242],
      ![-4, -4, -4, 62, 64], ![417, -26, -26, 432, -3543]],
    ![![4958, -654, 1, 1, -4], ![-2141, 853, -1, -1, 2], ![351, -140, 54, 73, -73],
      ![1128, -449, 173, -188, 187], ![0, 0, 0, 0, 107]]]

/-- Approximate inverse Jacobians at the box centers. -/
def approxInvQ (k : Fin 7) : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun i j => approxInvNums k i j / 100

/-- The common box radius. -/
def radiusQ : ℚ := 1 / 10 ^ 9

/-- The pentagons with positive Jacobian determinant. -/
def positiveIndices : Finset (Fin 7) := {2, 3, 4, 5}

set_option maxRecDepth 100000

theorem normalsQ_check :
    (∀ i, dot (normalsQ i) (normalsQ i) = 1) ∧ (∀ i, 0 < sine normalsQ i) ∧
      ∀ i j, i ≠ j → cross (normalsQ i) (normalsQ j) ≠ 0 := by
  decide +kernel

theorem edgeMatrix_rowsum_check : ∀ i, ∑ j, |edgeMatrix normalsQ i j| ≤ 111 := by
  decide +kernel

theorem residual_check : ∀ k i,
    |(approxInvQ k *ᵥ (quadMap (edgeMatrix normalsQ) (centersQ k) - targetQ)) i| ≤
      radiusQ / 2 := by
  decide +kernel

theorem contraction_check : ∀ k i,
    ∑ j, |(1 - approxInvQ k * quadJac (edgeMatrix normalsQ) (centersQ k)) i j| +
      (∑ j, |approxInvQ k i j|) * (radiusQ * 111) ≤ 1 / 2 := by
  decide +kernel

theorem support_check : ∀ k i, radiusQ < centersQ k i := by
  decide +kernel

theorem edge_check : ∀ k i,
    radiusQ * ∑ j, |edgeMatrix normalsQ i j| < (edgeMatrix normalsQ *ᵥ centersQ k) i := by
  decide +kernel

theorem slack_check : ∀ k i n, n ≠ i → n ≠ i + 1 →
    radiusQ * (1 + |cross (normalsQ n) (normalsQ (i + 1)) / sine normalsQ i| +
        |cross (normalsQ i) (normalsQ n) / sine normalsQ i|) <
      centersQ k n - cross (normalsQ n) (normalsQ (i + 1)) / sine normalsQ i * centersQ k i -
        cross (normalsQ i) (normalsQ n) / sine normalsQ i * centersQ k (i + 1) := by
  decide +kernel

theorem separation_check : ∀ k l, k ≠ l → 2 * radiusQ < |centersQ k 0 - centersQ l 0| := by
  decide +kernel

theorem det_sign_check : ∀ k,
    (k ∈ positiveIndices → 0 < (approxInvQ k).det) ∧
      (k ∉ positiveIndices → (approxInvQ k).det < 0) := by
  decide +kernel

/-! ## Algebra of the cone-volume map -/

section Algebra

variable {K : Type*} [Field K]

theorem edgeMatrix_mulVec (u : Fin 5 → K × K) (h : Fin 5 → K) (i : Fin 5) :
    (edgeMatrix u *ᵥ h) i = (sine u i)⁻¹ * h (i + 1) + (sine u (i - 1))⁻¹ * h (i - 1) -
      cross (u (i - 1)) (u (i + 1)) / (sine u (i - 1) * sine u i) * h i := by
  have h1 : i + 1 ≠ i - 1 := by revert i; decide
  have h2 : i + 1 ≠ i := by revert i; decide
  have h3 : i - 1 ≠ i := by revert i; decide
  have hrow : ∀ j, edgeMatrix u i j = (if j = i + 1 then (sine u i)⁻¹ else 0) +
      (if j = i - 1 then (sine u (i - 1))⁻¹ else 0) +
      (if j = i then -cross (u (i - 1)) (u (i + 1)) / (sine u (i - 1) * sine u i) else 0) := by
    intro j
    simp only [edgeMatrix, of_apply]
    by_cases ha : j = i + 1
    · subst ha; simp [h1, h2]
    by_cases hb : j = i - 1
    · subst hb; simp [h3, Ne.symm h1]
    simp [ha, hb]
  simp only [mulVec, dotProduct, hrow, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem edge_aux (a b c : K × K) (x y z : K) (s0 : cross a b ≠ 0)
    (s1 : cross b c ≠ 0) (hb : dot b b = 1) :
    cross b (((y * c.2 - z * b.2) / cross b c, (z * b.1 - y * c.1) / cross b c) -
        ((x * b.2 - y * a.2) / cross a b, (y * a.1 - x * b.1) / cross a b)) =
      (cross b c)⁻¹ * z + (cross a b)⁻¹ * x - cross a c / (cross a b * cross b c) * y := by
  have hS := mul_inv_cancel₀ s1
  have hT := mul_inv_cancel₀ s0
  simp only [div_eq_mul_inv, mul_inv, Prod.mk_sub_mk]
  generalize (cross b c)⁻¹ = S at hS ⊢
  generalize (cross a b)⁻¹ = T at hT ⊢
  simp only [cross, dot] at hS hT hb ⊢
  linear_combination (S * z + T * x - (a.1 * c.2 - a.2 * c.1) * (T * S) * y) * hb +
    y * S * (b.1 * c.1 + b.2 * c.2) * hT + y * T * (a.1 * b.1 + a.2 * b.2) * hS

/-- For unit normals, edge lengths are linear in the support numbers. -/
theorem edgeLength_eq (u : Fin 5 → K × K) (hu : ∀ i, dot (u i) (u i) = 1)
    (hs : ∀ i, sine u i ≠ 0) (h : Fin 5 → K) (i : Fin 5) :
    edgeLength u h i = (edgeMatrix u *ᵥ h) i := by
  have s0 := hs (i - 1)
  simp only [sine, sub_add_cancel] at s0
  rw [edgeMatrix_mulVec]
  simp only [edgeLength, vertex, sine, sub_add_cancel]
  exact edge_aux _ _ _ _ _ _ s0 (hs i) (hu i)

theorem coneVolume_eq (u : Fin 5 → K × K) (hu : ∀ i, dot (u i) (u i) = 1)
    (hs : ∀ i, sine u i ≠ 0) : coneVolume u = quadMap (edgeMatrix u) := by
  funext h i
  simp [coneVolume, quadMap, edgeLength_eq u hu hs]

/-- Each vertex expressed through the two support numbers that define it. -/
theorem dot_vertex (u : Fin 5 → K × K) (hs : ∀ i, sine u i ≠ 0) (h : Fin 5 → K)
    (i n : Fin 5) :
    dot (u n) (vertex u h i) = cross (u n) (u (i + 1)) / sine u i * h i +
      cross (u i) (u n) / sine u i * h (i + 1) := by
  have := hs i
  simp only [dot, vertex, cross, sine] at this ⊢
  field_simp
  ring

theorem quadJac_mulVec {n : ℕ} (L : Matrix (Fin n) (Fin n) K) (h v : Fin n → K) :
    quadJac L h *ᵥ v = fun i => (h i * (L *ᵥ v) i + (L *ᵥ h) i * v i) / 2 := by
  ext i
  simp only [quadJac, mulVec, dotProduct, of_apply, add_div, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp only [ite_true]
    ring

/-- A quadratic map's difference is its Jacobian at the midpoint applied to the step. -/
theorem quadMap_sub [CharZero K] {n : ℕ} (L : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    quadMap L x - quadMap L y = quadJac L ((1 / 2 : K) • (x + y)) *ᵥ (x - y) := by
  rw [quadJac_mulVec]
  ext i
  simp only [quadMap, Pi.sub_apply, mulVec_sub, mulVec_smul, mulVec_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
  ring

theorem quadJac_add {n : ℕ} (L : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    quadJac L (x + y) = quadJac L x + quadJac L y := by
  ext i j
  simp only [quadJac, of_apply, Matrix.add_apply, mulVec_add, Pi.add_apply]
  split_ifs <;> ring

theorem quadMap_smul {n : ℕ} (L : Matrix (Fin n) (Fin n) K) (c : K) (h : Fin n → K) :
    quadMap L (c • h) = c ^ 2 • quadMap L h := by
  ext i
  simp only [quadMap, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem quadJac_smul {n : ℕ} (L : Matrix (Fin n) (Fin n) K) (c : K) (h : Fin n → K) :
    quadJac L (c • h) = c • quadJac L h := by
  ext i j
  simp only [quadJac, of_apply, mulVec_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

end Algebra

/-! ## The derivative -/

theorem quadMap_hasFDerivAt {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    HasFDerivAt (quadMap L) (Matrix.toLin' (quadJac L h)).toContinuousLinearMap h := by
  let lin : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.toLin' L).toContinuousLinearMap
  rw [hasFDerivAt_pi']
  intro i
  let p : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let e : (Fin n → ℝ) →L[ℝ] ℝ := p.comp lin
  have hd := ((p.hasFDerivAt (x := h)).mul (e.hasFDerivAt (x := h))).const_mul (1 / 2 : ℝ)
  convert hd using 1
  · ext x
    simp [quadMap, p, e, lin, Matrix.toLin'_apply]
    ring
  ext v
  have := congrFun (quadJac_mulVec L h v) i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at this ⊢
  rw [this]
  simp [p, e, lin, Matrix.toLin'_apply]
  ring

/-- The Jacobian matrix is the Fréchet derivative of the cone-volume map. -/
theorem coneVolume_hasFDerivAt (u : Fin 5 → ℝ × ℝ) (hu : ∀ i, dot (u i) (u i) = 1)
    (hs : ∀ i, sine u i ≠ 0) (h : Fin 5 → ℝ) :
    HasFDerivAt (coneVolume u) (Matrix.toLin' (coneVolumeJac u h)).toContinuousLinearMap h := by
  rw [coneVolume_eq u hu hs]
  exact quadMap_hasFDerivAt _ h

/-! ## Row-sum bounds and a contraction engine on `ℓ∞` boxes -/

section Engine

variable {n : ℕ}

theorem abs_mulVec_le (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) {c q : ℝ} {i : Fin n}
    (hc : 0 ≤ c) (hv : ∀ j, |v j| ≤ c) (hM : ∑ j, |M i j| ≤ q) :
    |(M *ᵥ v) i| ≤ q * c :=
  calc |(M *ᵥ v) i| = |∑ j, M i j * v j| := rfl
    _ ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M i j| * c := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j, |M i j|) * c := by rw [Finset.sum_mul]
    _ ≤ q * c := mul_le_mul_of_nonneg_right hM hc

/-- A matrix within row-sum distance `q < 1` of the identity has positive determinant. -/
theorem det_pos_of_rowsum (M : Matrix (Fin n) (Fin n) ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (hM : ∀ i, ∑ j, |(1 - M) i j| ≤ q) : 0 < M.det := by
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t • (1 - M)).det ≠ 0 := by
    intro t ht hdet
    obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hfix : (t • (1 - M)) *ᵥ v = v := by
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at hz
      exact hz.symm
    have hrow : ∀ i, ∑ j, |(t • (1 - M)) i j| ≤ t * q := fun i => by
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hM i) ht.1
    have hb : ∀ i, ‖v i‖ ≤ t * q * ‖v‖ := fun i => by
      rw [Real.norm_eq_abs]
      conv_lhs => rw [← hfix]
      exact abs_mulVec_le _ _ (norm_nonneg v)
        (fun j => by simpa using norm_le_pi_norm v j) (hrow i)
    have hnorm : ‖v‖ ≤ t * q * ‖v‖ :=
      (pi_norm_le_iff_of_nonneg (by have := ht.1; positivity)).mpr hb
    have htq : t * q < 1 := by nlinarith [ht.2]
    have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    exact hv (norm_eq_zero.mp this)
  have hcont : Continuous fun t : ℝ => (1 - t • (1 - M)).det := by fun_prop
  by_contra hle
  push Not at hle
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ by simp [hle])
  exact hne t ht hz

/-- A uniform row-sum bound on a box from the bound at its center. -/
theorem rowsum_of_center (L A : Matrix (Fin n) (Fin n) ℝ) (h₀ : Fin n → ℝ) {r lam q : ℝ}
    (hr : 0 ≤ r) (hL : ∀ k, ∑ j, |L k j| ≤ lam)
    (hc : ∀ i, ∑ j, |(1 - A * quadJac L h₀) i j| + (∑ j, |A i j|) * (r * lam) ≤ q)
    (m : Fin n → ℝ) (hm : ∀ i, |m i - h₀ i| ≤ r) (i : Fin n) :
    ∑ j, |(1 - A * quadJac L m) i j| ≤ q := by
  set e := m - h₀
  have hJ : quadJac L m = quadJac L h₀ + quadJac L e := by
    rw [← quadJac_add]; congr 1; simp [e]
  have he : ∀ j, |e j| ≤ r := hm
  have hJe : ∀ k, ∑ j, |quadJac L e k j| ≤ r * lam := fun k => by
    have hlam : 0 ≤ lam := (Finset.sum_nonneg fun j _ => abs_nonneg _).trans (hL k)
    have hLe := abs_mulVec_le L e hr he (hL k)
    calc ∑ j, |quadJac L e k j|
        ≤ ∑ j, (|e k| * |L k j| + if k = j then |(L *ᵥ e) k| else 0) / 2 :=
          Finset.sum_le_sum fun j _ => by
            simp only [quadJac, of_apply, abs_div, abs_two]
            gcongr
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul]
            split_ifs <;> simp
      _ = (|e k| * ∑ j, |L k j| + |(L *ᵥ e) k|) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mul_sum]
          simp
      _ ≤ (r * lam + lam * r) / 2 := by
          gcongr
          exacts [he k, hL k]
      _ = r * lam := by ring
  have hAJ : ∑ j, |(A * quadJac L e) i j| ≤ (∑ k, |A i k|) * (r * lam) :=
    calc ∑ j, |(A * quadJac L e) i j|
        ≤ ∑ j, ∑ k, |A i k| * |quadJac L e k j| :=
          Finset.sum_le_sum fun j _ => by
            rw [mul_apply]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
      _ = ∑ k, |A i k| * ∑ j, |quadJac L e k j| := by
          rw [Finset.sum_comm]; simp [Finset.mul_sum]
      _ ≤ ∑ k, |A i k| * (r * lam) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hJe k) (abs_nonneg _)
      _ = (∑ k, |A i k|) * (r * lam) := by rw [Finset.sum_mul]
  calc ∑ j, |(1 - A * quadJac L m) i j|
      = ∑ j, |(1 - A * quadJac L h₀) i j - (A * quadJac L e) i j| := by
        simp [hJ, mul_add, sub_add_eq_sub_sub]
    _ ≤ ∑ j, (|(1 - A * quadJac L h₀) i j| + |(A * quadJac L e) i j|) :=
        Finset.sum_le_sum fun j _ => abs_sub _ _
    _ ≤ q := by rw [Finset.sum_add_distrib]; linarith [hc i]

theorem mem_box_iff {h₀ x : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.closedBall h₀ r ↔ ∀ i, |x i - h₀ i| ≤ r := by
  simp [Metric.mem_closedBall, dist_pi_le_iff hr, Real.dist_eq]

/-- Newton–Kantorovich with a frozen approximate inverse `A` on an `ℓ∞` box. -/
theorem quad_newton (L A : Matrix (Fin n) (Fin n) ℝ) (γ h₀ : Fin n → ℝ) {r q η : ℝ}
    (hr : 0 ≤ r) (hq0 : 0 ≤ q) (hq : q < 1)
    (hη : ∀ i, |(A *ᵥ (quadMap L h₀ - γ)) i| ≤ η)
    (hcontr : ∀ m, (∀ i, |m i - h₀ i| ≤ r) → ∀ i, ∑ j, |(1 - A * quadJac L m) i j| ≤ q)
    (hself : η + q * r ≤ r) :
    ∃ h, (∀ i, |h i - h₀ i| ≤ r) ∧ quadMap L h = γ ∧ 0 < A.det * (quadJac L h).det := by
  set T : (Fin n → ℝ) → (Fin n → ℝ) := fun h => h - A *ᵥ (quadMap L h - γ) with hTdef
  have hT : ∀ x y, T x - T y = (1 - A * quadJac L ((1 / 2 : ℝ) • (x + y))) *ᵥ (x - y) := by
    intro x y
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← quadMap_sub]
    simp only [hTdef, mulVec_sub]
    abel
  have hlip : ∀ x y, (∀ i, |x i - h₀ i| ≤ r) → (∀ i, |y i - h₀ i| ≤ r) →
      ∀ i, |T x i - T y i| ≤ q * dist x y := by
    intro x y hx hy i
    have hm : ∀ i, |((1 / 2 : ℝ) • (x + y)) i - h₀ i| ≤ r := fun i => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have := abs_le.mp (hx i)
      have := abs_le.mp (hy i)
      rw [abs_le]
      constructor <;> linarith
    rw [← Pi.sub_apply, hT]
    exact abs_mulVec_le _ _ dist_nonneg
      (fun j => by simpa [Real.dist_eq] using dist_le_pi_dist x y j) (hcontr _ hm i)
  have hmaps : ∀ x, (∀ i, |x i - h₀ i| ≤ r) → ∀ i, |T x i - h₀ i| ≤ r := by
    intro x hx i
    have h1 := hlip x h₀ hx (fun i => by simp [hr]) i
    have h2 : dist x h₀ ≤ r :=
      (dist_pi_le_iff hr).mpr fun i => by simpa [Real.dist_eq] using hx i
    have h3 : T h₀ i - h₀ i = -(A *ᵥ (quadMap L h₀ - γ)) i := by simp [hTdef]
    calc |T x i - h₀ i| = |(T x i - T h₀ i) + (T h₀ i - h₀ i)| := by ring_nf
      _ ≤ |T x i - T h₀ i| + |T h₀ i - h₀ i| := abs_add_le _ _
      _ ≤ q * r + η := add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 hq0))
          (by rw [h3, abs_neg]; exact hη i)
      _ ≤ r := by linarith
  have hS : ∀ x, x ∈ Metric.closedBall h₀ r ↔ ∀ i, |x i - h₀ i| ≤ r := fun x => mem_box_iff hr
  have : CompleteSpace (Metric.closedBall h₀ r) := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty (Metric.closedBall h₀ r) := ⟨⟨h₀, Metric.mem_closedBall_self hr⟩⟩
  let Tr : Metric.closedBall h₀ r → Metric.closedBall h₀ r :=
    fun x => ⟨T x, (hS _).mpr (hmaps x ((hS x).mp x.2))⟩
  have hcon : ContractingWith q.toNNReal Tr := by
    refine ⟨Real.toNNReal_lt_one.mpr hq, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.coe_toNNReal q hq0]
    exact (dist_pi_le_iff (mul_nonneg hq0 dist_nonneg)).mpr fun i => by
      rw [Real.dist_eq]
      exact hlip x y ((hS x).mp x.2) ((hS y).mp y.2) i
  set p := ContractingWith.fixedPoint Tr hcon
  have hp : Tr p = p := hcon.fixedPoint_isFixedPt
  have hpbox := (hS p).mp p.2
  have hTp : T p = p := congrArg Subtype.val hp
  have hzero : A *ᵥ (quadMap L p - γ) = 0 := sub_eq_self.mp hTp
  have hdet := det_pos_of_rowsum _ hq0 hq (hcontr p hpbox)
  rw [det_mul] at hdet
  refine ⟨p, hpbox, ?_, hdet⟩
  by_contra hne
  have h0 : A.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, sub_ne_zero.mpr hne, hzero⟩
  rw [h0, zero_mul] at hdet
  exact lt_irrefl _ hdet

end Engine

/-! ## Scaling -/

theorem vertex_smul (u : Fin 5 → ℝ × ℝ) (c : ℝ) (h : Fin 5 → ℝ) (i : Fin 5) :
    vertex u (c • h) i = c • vertex u h i := by
  ext <;> simp only [vertex, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd] <;> ring

theorem IsConvexPentagon.smul {u : Fin 5 → ℝ × ℝ} {h : Fin 5 → ℝ} (hh : IsConvexPentagon u h)
    {c : ℝ} (hc : 0 < c) : IsConvexPentagon u (c • h) := by
  obtain ⟨hu, hs, h1, h2, h3⟩ := hh
  refine ⟨hu, hs, fun i => by simpa using mul_pos hc (h1 i), fun i => ?_, fun i n hi hi' => ?_⟩
  · have : edgeLength u (c • h) i = c * edgeLength u h i := by
      simp only [edgeLength, vertex_smul, ← smul_sub, cross, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    rw [this]
    exact mul_pos hc (h2 i)
  · have : dot (u n) (vertex u (c • h) i) = c * dot (u n) (vertex u h i) := by
      simp only [dot, vertex_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [this, Pi.smul_apply, smul_eq_mul]
    exact mul_lt_mul_of_pos_left (h3 i n hi hi') hc

/-! ## Transfer from `ℚ` to `ℝ` -/

noncomputable section

/-- The five rational unit normals, viewed in the real plane. -/
def uSeven (i : Fin 5) : ℝ × ℝ := unitNormal (tangents i : ℝ)

/-- The prescribed cone volumes. -/
def coneTarget : Fin 5 → ℝ := ![9, 140, 88708, 11122, 21]

private def castP (a : ℚ × ℚ) : ℝ × ℝ := ((a.1 : ℝ), (a.2 : ℝ))
private def castV {ι : Type*} (v : ι → ℚ) : ι → ℝ := fun i => (v i : ℝ)
private def castM (M : Matrix (Fin 5) (Fin 5) ℚ) : Matrix (Fin 5) (Fin 5) ℝ :=
  (Rat.castHom ℝ).mapMatrix M

@[simp] private theorem castM_apply (M : Matrix (Fin 5) (Fin 5) ℚ) (i j : Fin 5) :
    castM M i j = (M i j : ℝ) := rfl

@[simp] private theorem castV_apply {ι : Type*} (v : ι → ℚ) (i : ι) :
    castV v i = (v i : ℝ) := rfl

private theorem uSeven_eq (i : Fin 5) : uSeven i = castP (normalsQ i) := by
  simp [uSeven, castP, normalsQ, unitNormal]

private theorem cross_cast (a b : ℚ × ℚ) : cross (castP a) (castP b) = ((cross a b : ℚ) : ℝ) := by
  simp [cross, castP]

private theorem dot_cast (a b : ℚ × ℚ) : dot (castP a) (castP b) = ((dot a b : ℚ) : ℝ) := by
  simp [dot, castP]

private theorem sine_cast (i : Fin 5) : sine uSeven i = ((sine normalsQ i : ℚ) : ℝ) := by
  simp only [sine, uSeven_eq, cross_cast]

private theorem edgeMatrix_cast : edgeMatrix uSeven = castM (edgeMatrix normalsQ) := by
  ext i j
  simp only [edgeMatrix, castM_apply, of_apply, sine_cast, uSeven_eq, cross_cast]
  split_ifs <;> push_cast <;> rfl

private theorem castM_mulVec (M : Matrix (Fin 5) (Fin 5) ℚ) (v : Fin 5 → ℚ) :
    castM M *ᵥ castV v = castV (M *ᵥ v) := by
  ext i
  simp [mulVec, dotProduct]

private theorem castM_one_sub_mul (A B : Matrix (Fin 5) (Fin 5) ℚ) :
    1 - castM A * castM B = castM (1 - A * B) := by
  simp only [castM, map_sub, map_mul, map_one]

private theorem quadMap_cast (L : Matrix (Fin 5) (Fin 5) ℚ) (h : Fin 5 → ℚ) :
    quadMap (castM L) (castV h) = castV (quadMap L h) := by
  ext i
  simp only [quadMap, castM_mulVec, castV_apply]
  push_cast
  ring

private theorem quadJac_cast (L : Matrix (Fin 5) (Fin 5) ℚ) (h : Fin 5 → ℚ) :
    quadJac (castM L) (castV h) = castM (quadJac L h) := by
  ext i j
  simp only [quadJac, castM_mulVec, of_apply, castM_apply, castV_apply]
  split_ifs <;> push_cast <;> ring

private theorem normals_unit (i : Fin 5) : dot (uSeven i) (uSeven i) = 1 := by
  rw [uSeven_eq, dot_cast, normalsQ_check.1 i, Rat.cast_one]

private theorem normals_sine (i : Fin 5) : 0 < sine uSeven i := by
  rw [sine_cast]
  exact_mod_cast normalsQ_check.2.1 i

/-- The five rational normals are unit vectors, each consecutive pair (cyclically) has positive
cross product, and no two are parallel. These tests alone allow a two-turn order; the tangents
`tangents` themselves give a single counterclockwise turn. -/
theorem rational_five_normals_general_position :
    (∀ i, dot (uSeven i) (uSeven i) = 1) ∧ (∀ i, 0 < sine uSeven i) ∧
      ∀ i j, i ≠ j → cross (uSeven i) (uSeven j) ≠ 0 := by
  refine ⟨normals_unit, normals_sine, fun i j hij => ?_⟩
  rw [uSeven_eq, uSeven_eq, cross_cast]
  exact_mod_cast normalsQ_check.2.2 i j hij

/-! ## Seven certified pentagons -/

/-- Each certified box contains a strictly convex pentagon with the scaled target volumes. -/
theorem certified_root (k : Fin 7) : ∃ h : Fin 5 → ℝ,
    (∀ i, |h i - centersQ k i| ≤ radiusQ) ∧ IsConvexPentagon uSeven h ∧
      quadMap (edgeMatrix uSeven) h = castV targetQ ∧
      0 < ((approxInvQ k).det : ℝ) * (quadJac (edgeMatrix uSeven) h).det := by
  have hr : (0 : ℝ) ≤ radiusQ := by norm_num [radiusQ]
  have hs : ∀ i, sine uSeven i ≠ 0 := fun i => (normals_sine i).ne'
  obtain ⟨h, hbox, hroot, hdet⟩ := quad_newton (edgeMatrix uSeven) (castM (approxInvQ k))
    (castV targetQ) (castV (centersQ k)) (r := radiusQ) (q := 1 / 2) (η := radiusQ / 2) hr
    (by norm_num) (by norm_num)
    (fun i => by
      rw [edgeMatrix_cast, quadMap_cast, show castV (quadMap (edgeMatrix normalsQ)
        (centersQ k)) - castV targetQ = castV (quadMap (edgeMatrix normalsQ) (centersQ k) -
          targetQ) by ext; simp, castM_mulVec, castV_apply]
      exact_mod_cast residual_check k i)
    (rowsum_of_center _ _ _ hr (lam := 111) (q := 1 / 2)
      (fun i => by
        simp only [edgeMatrix_cast, castM_apply]
        exact_mod_cast edgeMatrix_rowsum_check i)
      (fun i => by
        rw [edgeMatrix_cast, quadJac_cast, castM_one_sub_mul]
        simp only [castM_apply]
        refine ((Rat.cast_le (K := ℝ)).mpr (contraction_check k i)).trans_eq' ?_ |>.trans_eq ?_
        · push_cast; rfl
        · norm_num))
    (by linarith)
  have hdet' : (castM (approxInvQ k)).det = ((approxInvQ k).det : ℝ) := by
    exact ((Rat.castHom ℝ).map_det _).symm
  rw [hdet'] at hdet
  have hb : ∀ j, h j - radiusQ ≤ centersQ k j ∧ (centersQ k j : ℝ) ≤ h j + radiusQ :=
    fun j => by have := abs_le.mp (hbox j); simp only [castV_apply] at this; constructor <;> linarith
  refine ⟨h, hbox, ⟨normals_unit, normals_sine, fun i => ?_, fun i => ?_,
    fun i n hi hi' => ?_⟩, hroot, hdet⟩
  · have : (radiusQ : ℝ) < centersQ k i := by exact_mod_cast support_check k i
    linarith [hb i]
  · rw [edgeLength_eq _ normals_unit hs]
    have hm : (radiusQ : ℝ) * ∑ j, |edgeMatrix uSeven i j| <
        (edgeMatrix uSeven *ᵥ castV (centersQ k)) i := by
      rw [edgeMatrix_cast, castM_mulVec]
      simp only [castM_apply, castV_apply, mulVec, dotProduct]
      exact_mod_cast edge_check k i
    have he := abs_mulVec_le (edgeMatrix uSeven) (h - castV (centersQ k)) (i := i) hr hbox le_rfl
    rw [mulVec_sub, Pi.sub_apply] at he
    linarith [(abs_le.mp he).1]
  · rw [dot_vertex _ hs]
    have hm := slack_check k i n hi hi'
    simp only [sine_cast, uSeven_eq, cross_cast, ← Rat.cast_div]
    set x := cross (normalsQ n) (normalsQ (i + 1)) / sine normalsQ i
    set y := cross (normalsQ i) (normalsQ n) / sine normalsQ i
    have hm' : (radiusQ : ℝ) * (1 + |(x : ℝ)| + |(y : ℝ)|) <
        centersQ k n - x * centersQ k i - y * centersQ k (i + 1) := by exact_mod_cast hm
    have ex : |(x : ℝ) * (h i - centersQ k i)| ≤ |(x : ℝ)| * radiusQ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbox i) (abs_nonneg _)
    have ey : |(y : ℝ) * (h (i + 1) - centersQ k (i + 1))| ≤ |(y : ℝ)| * radiusQ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbox (i + 1)) (abs_nonneg _)
    rw [mul_sub] at ex ey
    linarith [(abs_le.mp ex).2, (abs_le.mp ey).2, hb n]

/-- Seven distinct strictly convex pentagons share the normals `uSeven` and the cone volumes
`(9, 140, 88708, 11122, 21)`. Each is a nonsingular point of the cone-volume map; four have
positive and three negative Jacobian determinant. -/
theorem seven_distinct_nonsingular_pentagons :
    ∃ h : Fin 7 → Fin 5 → ℝ, Function.Injective h ∧
      (∀ k, IsConvexPentagon uSeven (h k) ∧ coneVolume uSeven (h k) = coneTarget ∧
        HasFDerivAt (coneVolume uSeven)
          (Matrix.toLin' (coneVolumeJac uSeven (h k))).toContinuousLinearMap (h k) ∧
        (coneVolumeJac uSeven (h k)).det ≠ 0) ∧
      (Finset.univ.filter fun k => 0 < (coneVolumeJac uSeven (h k)).det).card = 4 ∧
      (Finset.univ.filter fun k => (coneVolumeJac uSeven (h k)).det < 0).card = 3 := by
  choose hs hbox hconv hroot hdet using certified_root
  have hsin : ∀ i, sine uSeven i ≠ 0 := fun i => (normals_sine i).ne'
  set c := Real.sqrt 200000
  have hc : 0 < c := by positivity
  have hc2 : c ^ 2 = 200000 := Real.sq_sqrt (by norm_num)
  have hjac : ∀ k, (coneVolumeJac uSeven (c • hs k)).det =
      c ^ 5 * (quadJac (edgeMatrix uSeven) (hs k)).det := fun k => by
    simp [coneVolumeJac, quadJac_smul]
  have hsign : ∀ k, (0 < (coneVolumeJac uSeven (c • hs k)).det ↔ k ∈ positiveIndices) ∧
      ((coneVolumeJac uSeven (c • hs k)).det < 0 ↔ k ∉ positiveIndices) := fun k => by
    have h5 : 0 < c ^ 5 := by positivity
    rw [hjac]
    set d := (quadJac (edgeMatrix uSeven) (hs k)).det
    have hpos := pos_iff_pos_of_mul_pos (hdet k)
    have hneg := neg_iff_neg_of_mul_pos (hdet k)
    have d1 : k ∈ positiveIndices → (0 : ℝ) < (approxInvQ k).det :=
      fun hk => by exact_mod_cast (det_sign_check k).1 hk
    have d2 : k ∉ positiveIndices → ((approxInvQ k).det : ℝ) < 0 :=
      fun hk => by exact_mod_cast (det_sign_check k).2 hk
    constructor
    · constructor
      · intro h
        by_contra hk
        exact lt_asymm (hneg.mp (d2 hk)) (pos_of_mul_pos_right h h5.le)
      · intro hk
        exact mul_pos h5 (hpos.mp (d1 hk))
    · constructor
      · intro h hk
        exact lt_asymm (neg_of_mul_neg_right h h5.le) (hpos.mp (d1 hk))
      · intro hk
        exact mul_neg_of_pos_of_neg h5 (hneg.mp (d2 hk))
  refine ⟨fun k => c • hs k, fun k l hkl => ?_, fun k => ⟨(hconv k).smul hc, ?_, ?_, ?_⟩, ?_, ?_⟩
  · by_contra hne
    have h0 : hs k 0 = hs l 0 := by
      have := congrFun (show c • hs k = c • hs l from hkl) 0
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ hc.ne' this
    have hsep : (2 * radiusQ : ℝ) < |(centersQ k 0 : ℝ) - centersQ l 0| := by
      exact_mod_cast separation_check k l hne
    have h1 := abs_le.mp (hbox k 0)
    have h2 := abs_le.mp (hbox l 0)
    have : |(centersQ k 0 : ℝ) - centersQ l 0| ≤ 2 * radiusQ := by
      rw [abs_le]; constructor <;> linarith
    linarith
  · rw [coneVolume_eq _ normals_unit hsin, quadMap_smul, hroot, hc2]
    ext i
    fin_cases i <;> norm_num [targetQ, coneTarget]
  · exact coneVolume_hasFDerivAt _ normals_unit hsin _
  · intro h0
    by_cases hk : k ∈ positiveIndices
    · exact (lt_irrefl _ (h0 ▸ (hsign k).1.mpr hk))
    · exact (lt_irrefl _ (h0 ▸ (hsign k).2.mpr hk))
  · rw [show (Finset.univ.filter fun k => 0 < (coneVolumeJac uSeven (c • hs k)).det) =
      positiveIndices from by ext k; simp [(hsign k).1]]
    rfl
  · rw [show (Finset.univ.filter fun k => (coneVolumeJac uSeven (c • hs k)).det < 0) =
      positiveIndicesᶜ from by ext k; simp [(hsign k).2]]
    rfl

end

end Minimal.Geometry
