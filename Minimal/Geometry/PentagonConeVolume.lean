import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

/-!
# Cone volumes for regular planar normals

Assumes regular planar normals and positive support numbers, with positive edge lengths
for the pentagon. Derives a unique triangle solution for positive data, the exact square
family for positive data with equal opposite-pair sums, and a sharp bound of five pentagon
solutions for positive reflection-symmetric data. Refutes pentagon uniqueness with five
geometrically certified nonsingular solutions at `(7, 4, 1, 1, 4)`, which minimizes the sum
and largest coordinate among positive reflection-symmetric integer targets with five solutions.
-/

namespace Minimal.Geometry

open scoped Matrix

noncomputable section

/-- Twice the cosine of the turning angle between consecutive pentagon normals. -/
def reg5Kappa : ℝ := (Real.sqrt 5 - 1) / 2

local notation "κ" => reg5Kappa

private theorem kappa_bounds : (0.618033988749 : ℝ) < κ ∧
    κ < (0.618033988750 : ℝ) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  unfold reg5Kappa
  constructor
  · by_contra! h
    nlinarith [sq_nonneg (Real.sqrt 5 - (2236067977498 / 10^12 : ℝ)),
      mul_nonneg hp (show 0 ≤ (2236067977498 / 10^12 : ℝ) - Real.sqrt 5 by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 5 - (2236067977500 / 10^12 : ℝ)
        by linarith) (show 0 ≤ Real.sqrt 5 + (2236067977500 / 10^12 : ℝ) by positivity)]

private theorem kappa_pos : 0 < κ := by linarith [kappa_bounds.1]
private theorem kappa_lt_one : κ < 1 := by linarith [kappa_bounds.2]

private theorem kappa_sq : κ ^ 2 = 1 - κ := by
  unfold reg5Kappa
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem kappa_cube : κ ^ 3 = 2 * κ - 1 := by
  linear_combination κ * kappa_sq - kappa_sq

private theorem kappa_four : κ ^ 4 = 2 - 3 * κ := by
  linear_combination κ * kappa_cube + 2 * kappa_sq

private theorem kappa_five : κ ^ 5 = 5 * κ - 3 := by
  linear_combination κ * kappa_four - 3 * kappa_sq

private theorem kappa_six : κ ^ 6 = 5 - 8 * κ := by
  linear_combination κ * kappa_five + 5 * kappa_sq

/-- The sine of the turning angle between consecutive pentagon normals. -/
def reg5Sine : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 8)

local notation "s₅" => reg5Sine

private theorem sine_pos : 0 < s₅ := by unfold reg5Sine; positivity

private theorem sine_sq : s₅ ^ 2 = 1 - κ ^ 2 / 4 := by
  unfold reg5Sine
  rw [Real.sq_sqrt (by positivity), kappa_sq]
  unfold reg5Kappa
  ring

local macro "golden_ring" : tactic =>
  `(tactic| (ring_nf <;>
    try simp only [sine_sq, kappa_sq, kappa_cube, kappa_four, kappa_five, kappa_six] <;>
    ring_nf <;> try simp only [kappa_sq, kappa_cube, kappa_four] <;> ring))

theorem two_cos_two_pi_div_five : 2 * Real.cos (2 * Real.pi / 5) = κ := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
    Real.cos_pi_div_five]
  unfold reg5Kappa
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem sin_two_pi_div_five : Real.sin (2 * Real.pi / 5) = s₅ := by
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
  have hc := two_cos_two_pi_div_five
  have hp : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have he : (Real.sin (2 * Real.pi / 5)) ^ 2 = s₅ ^ 2 := by
    rw [sine_sq, show κ = 2 * Real.cos (2 * Real.pi / 5) from hc.symm]
    nlinarith
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (by linarith [sine_pos])

/-- Counterclockwise outward unit normals for the regular pentagon. -/
def reg5Normals : Fin 5 → ℝ × ℝ :=
  ![(1, 0), (κ / 2, s₅), (-(1 + κ) / 2, κ * s₅),
    (-(1 + κ) / 2, -(κ * s₅)), (κ / 2, -s₅)]

private def normalDot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2
private def normalCross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

theorem reg5Normals_unit (i : Fin 5) : normalDot (reg5Normals i) (reg5Normals i) = 1 := by
  fin_cases i <;> simp [reg5Normals, normalDot] <;> golden_ring

theorem reg5Normals_consecutive (i : Fin 5) :
    normalDot (reg5Normals i) (reg5Normals (i + 1)) = κ / 2 ∧
    normalCross (reg5Normals i) (reg5Normals (i + 1)) = s₅ := by
  fin_cases i <;> constructor <;>
    norm_num [reg5Normals, normalDot, normalCross, Fin.reduceAdd] <;> golden_ring

/-- The signed edge numerator for the five consecutive support lines. -/
def edgeNumerator_reg5 (h : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  h (i + 4) + h (i + 1) - κ * h i

/-- The length of edge `i` on the convex support cone. -/
def edgeLength_reg5 (h : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  edgeNumerator_reg5 h i / s₅

def IsReg5Convex (h : Fin 5 → ℝ) : Prop :=
  (∀ i, 0 < h i) ∧ (∀ i, 0 < edgeLength_reg5 h i)


/-- Intersection of consecutive supporting lines `i` and `i+1`. -/
def reg5Vertex (h : Fin 5 → ℝ) (i : Fin 5) : ℝ × ℝ :=
  let u := reg5Normals i
  let v := reg5Normals (i + 1)
  ((h i * v.2 - h (i + 1) * u.2) / s₅, (u.1 * h (i + 1) - v.1 * h i) / s₅)

private theorem reg5Vertex_on_lines (h : Fin 5 → ℝ) (i : Fin 5) :
    normalDot (reg5Normals i) (reg5Vertex h i) = h i ∧
    normalDot (reg5Normals (i + 1)) (reg5Vertex h i) = h (i + 1) := by
  have hcross := (reg5Normals_consecutive i).2
  unfold normalCross at hcross
  constructor <;> unfold reg5Vertex normalDot <;> field_simp [sine_pos.ne']
  · linear_combination h i * hcross
  · linear_combination h (i + 1) * hcross

private theorem reg5Normals_relations (i : Fin 5) (p : ℝ × ℝ) :
    normalDot (reg5Normals (i + 2)) p =
      κ * normalDot (reg5Normals (i + 1)) p - normalDot (reg5Normals i) p ∧
    normalDot (reg5Normals (i + 3)) p =
      -κ * (normalDot (reg5Normals i) p + normalDot (reg5Normals (i + 1)) p) ∧
    normalDot (reg5Normals (i + 4)) p =
      κ * normalDot (reg5Normals i) p - normalDot (reg5Normals (i + 1)) p := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [reg5Normals, normalDot, Fin.reduceAdd] <;> golden_ring

/-- The intersection of the five closed supporting half-planes. -/
def reg5SupportPolygon (h : Fin 5 → ℝ) : Set (ℝ × ℝ) :=
  {p | ∀ i, normalDot (reg5Normals i) p ≤ h i}

theorem reg5Vertex_mem_supportPolygon {h : Fin 5 → ℝ} (hc : IsReg5Convex h) (i : Fin 5) :
    reg5Vertex h i ∈ reg5SupportPolygon h := by
  obtain ⟨hi, hj⟩ := reg5Vertex_on_lines h i
  obtain ⟨h₂, h₃, h₄⟩ := reg5Normals_relations i (reg5Vertex h i)
  rw [hi, hj] at h₂ h₃ h₄
  have hs (j : Fin 5) : 0 < edgeNumerator_reg5 h j :=
    (div_pos_iff_of_pos_right sine_pos).mp (hc.2 j)
  have hsi := hs i
  have hsj := hs (i + 1)
  unfold edgeNumerator_reg5 at hsi hsj
  rw [add_assoc, show (1 + 4 : Fin 5) = 0 by decide, add_zero, add_assoc,
    show (1 + 1 : Fin 5) = 2 by decide] at hsj
  have cover (j : Fin 5) : normalDot (reg5Normals (i + j)) (reg5Vertex h i) ≤ h (i + j) := by
    fin_cases j
    · change normalDot (reg5Normals (i + 0)) (reg5Vertex h i) ≤ h (i + 0)
      rw [add_zero, hi]
    · exact hj.le
    · change normalDot (reg5Normals (i + 2)) (reg5Vertex h i) ≤ h (i + 2)
      linarith
    · change normalDot (reg5Normals (i + 3)) (reg5Vertex h i) ≤ h (i + 3)
      rw [h₃]
      exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr kappa_pos.le)
        (add_nonneg (hc.1 _).le (hc.1 _).le)).trans (hc.1 _).le
    · change normalDot (reg5Normals (i + 4)) (reg5Vertex h i) ≤ h (i + 4)
      linarith
  intro j
  simpa only [add_sub_cancel] using cover (j - i)

private theorem dot_change_basis (u v p : ℝ × ℝ) (hu : normalDot u u = 1) :
    normalDot v p = normalDot u v * normalDot u p + normalCross u v * normalCross u p := by
  unfold normalDot normalCross at *
  linear_combination -(v.1 * p.1 + v.2 * p.2) * hu

private theorem reg5_edge_cross (h : Fin 5 → ℝ) (i : Fin 5) :
    normalCross (reg5Normals i) (reg5Vertex h i) -
      normalCross (reg5Normals i) (reg5Vertex h (i + 4)) = edgeLength_reg5 h i := by
  have hf : i + 4 + 1 = i := by
    rw [add_assoc, show (4 + 1 : Fin 5) = 0 by decide, add_zero]
  obtain ⟨h₀, h₁⟩ := reg5Vertex_on_lines h i
  obtain ⟨hm, h₀'⟩ := reg5Vertex_on_lines h (i + 4)
  rw [hf] at h₀'
  obtain ⟨hd, hcross⟩ := reg5Normals_consecutive i
  obtain ⟨hd', hcross'⟩ := reg5Normals_consecutive (i + 4)
  rw [hf] at hd' hcross'
  have hdc : normalDot (reg5Normals i) (reg5Normals (i + 4)) = κ / 2 := by
    unfold normalDot at hd' ⊢
    linear_combination hd'
  have hcc : normalCross (reg5Normals i) (reg5Normals (i + 4)) = -s₅ := by
    unfold normalCross at hcross' ⊢
    linear_combination -hcross'
  have hplus := dot_change_basis (reg5Normals i) (reg5Normals (i + 1)) (reg5Vertex h i)
    (reg5Normals_unit i)
  have hminus := dot_change_basis (reg5Normals i) (reg5Normals (i + 4)) (reg5Vertex h (i + 4))
    (reg5Normals_unit i)
  rw [h₀, h₁, hd, hcross] at hplus
  rw [hm, h₀', hdc, hcc] at hminus
  unfold edgeLength_reg5 edgeNumerator_reg5
  field_simp [sine_pos.ne']
  linear_combination -hplus - hminus

theorem edgeLength_reg5_eq_vertex_distance {h : Fin 5 → ℝ} (hc : IsReg5Convex h) (i : Fin 5) :
    let p := reg5Vertex h i
    let q := reg5Vertex h (i + 4)
    edgeLength_reg5 h i = Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  let p := reg5Vertex h i
  let q := reg5Vertex h (i + 4)
  let u := reg5Normals i
  have hf : i + 4 + 1 = i := by
    rw [add_assoc, show (4 + 1 : Fin 5) = 0 by decide, add_zero]
  have hp : normalDot u p = h i := (reg5Vertex_on_lines h i).1
  have hq := (reg5Vertex_on_lines h (i + 4)).2
  rw [hf] at hq
  change normalDot u q = h i at hq
  have hu : normalDot u u = 1 := reg5Normals_unit i
  have he : normalCross u p - normalCross u q = edgeLength_reg5 h i := reg5_edge_cross h i
  have hn : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 =
      (normalDot u p - normalDot u q) ^ 2 + (normalCross u p - normalCross u q) ^ 2 := by
    unfold normalDot normalCross
    unfold normalDot at hu
    linear_combination -((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * hu
  change edgeLength_reg5 h i = Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)
  rw [hn, hp, hq, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, he,
    Real.sqrt_sq (hc.2 i).le]

/-- Each coordinate is the area of the triangle from the origin to the corresponding edge. -/
def coneVolume_reg5 (h : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  h i * edgeLength_reg5 h i / 2

def IsReg5Solution (γ h : Fin 5 → ℝ) : Prop :=
  IsReg5Convex h ∧ coneVolume_reg5 h = γ

/-- The Jacobian in the standard coordinate bases of support numbers and cone volumes. -/
def coneVolumeJac_reg5 (h : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => (h i * edgeNumerator_reg5 (Pi.single j 1) i +
    (Pi.single j 1 : Fin 5 → ℝ) i * edgeNumerator_reg5 h i) / (2 * s₅)

theorem coneVolumeJac_reg5_eq_fderiv (h : Fin 5 → ℝ) (i j : Fin 5) :
    coneVolumeJac_reg5 h i j = fderiv ℝ coneVolume_reg5 h (Pi.single j 1) i := by
  let projection (k : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let edge (k : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
    projection (k + 4) + projection (k + 1) - κ • projection k
  let volume (k : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
    (2 * s₅)⁻¹ • (h k • edge k + edge k h • projection k)
  have hd : HasFDerivAt coneVolume_reg5 (ContinuousLinearMap.pi volume) h := by
    apply hasFDerivAt_pi.mpr
    intro k
    have hk := ((projection k).hasFDerivAt (x := h) |>.mul (edge k).hasFDerivAt).const_mul (2 * s₅)⁻¹
    convert hk using 1
    · ext x
      simp [projection, edge, edgeNumerator_reg5, coneVolume_reg5, edgeLength_reg5]
      ring
    · ext x
      simp [volume, projection, mul_comm]
  rw [hd.fderiv]
  simp [coneVolumeJac_reg5, volume, projection, edge, edgeNumerator_reg5]
  ring

/-- Reflection-invariant data in cyclic order. -/
def reg5Reflection (a b c : ℝ) : Fin 5 → ℝ := ![a, b, c, c, b]

private def shape (r t d e : ℝ) : Fin 5 → ℝ := ![t, r + d, 1 + e, 1 - e, r - d]

private def liftShape (q r t d e : ℝ) : Fin 5 → ℝ :=
  fun i => Real.sqrt (2 * s₅ * q) * shape r t d e i

private def center (r : ℝ) := r + 1 - κ
private def gap (r : ℝ) := r - 2 * κ
private def turning (r : ℝ) := r ^ 2 - 2 * κ * r + 1
private def height (r : ℝ) := 2 * κ * turning r
private def numerator (r : ℝ) := (r - 1 - κ) * turning r
private def areaFactor (r : ℝ) := 4 * κ ^ 2 * numerator r

private theorem center_pos {r : ℝ} (hr : 0 < r) : 0 < center r := by
  unfold center
  linarith [kappa_lt_one]

private theorem turning_pos (r : ℝ) : 0 < turning r := by
  unfold turning
  nlinarith [sq_nonneg (r - κ), kappa_sq, kappa_pos]

private theorem height_pos (r : ℝ) : 0 < height r :=
  mul_pos (mul_pos (by norm_num) kappa_pos) (turning_pos r)

private theorem gap_pos {r : ℝ} (hr : 1 + κ < r) : 0 < gap r := by
  unfold gap
  linarith [kappa_lt_one]

private theorem areaFactor_pos {r : ℝ} (hr : 1 + κ < r) : 0 < areaFactor r := by
  unfold areaFactor numerator
  exact mul_pos (by positivity [kappa_pos]) (mul_pos (by linarith) (turning_pos r))

private theorem liftShape_volume {q : ℝ} (hq : 0 < q) (r t d e : ℝ) (i : Fin 5) :
    coneVolume_reg5 (liftShape q r t d e) i =
      q * (shape r t d e i * edgeNumerator_reg5 (shape r t d e) i) := by
  have h := Real.sq_sqrt ((by positivity [sine_pos, hq]) : 0 ≤ 2 * s₅ * q)
  unfold liftShape coneVolume_reg5 edgeLength_reg5 edgeNumerator_reg5
  field_simp [sine_pos.ne']
  linear_combination
    (shape r t d e i * (shape r t d e (i + 4) + shape r t d e (i + 1) -
      κ * shape r t d e i)) * h

private theorem convex_of_positive_volume {h γ : Fin 5 → ℝ}
    (hh : ∀ i, 0 < h i) (hγ : ∀ i, 0 < γ i) (hv : coneVolume_reg5 h = γ) :
    IsReg5Solution γ h := by
  refine ⟨⟨hh, fun i => ?_⟩, hv⟩
  have hei := congrFun hv i
  unfold coneVolume_reg5 at hei
  by_contra! hn
  have := mul_nonpos_of_nonneg_of_nonpos (hh i).le hn
  linarith [hγ i]

private theorem reflection_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ i, 0 < reg5Reflection a b c i := by
  intro i
  fin_cases i <;> simp [reg5Reflection, ha, hb, hc]

private theorem coordinates {h : Fin 5 → ℝ} (hp : ∀ i, 0 < h i) :
    ∃ q r t d e : ℝ, 0 < q ∧ 0 < r ∧ 0 < t ∧ -1 < e ∧ e < 1 ∧
      h = liftShape q r t d e := by
  let z := (h 2 + h 3) / 2
  have hz : 0 < z := half_pos (add_pos (hp 2) (hp 3))
  let q := z ^ 2 / (2 * s₅)
  have hq : 0 < q := div_pos (pow_pos hz _) (by positivity [sine_pos])
  let r := (h 1 + h 4) / (2 * z)
  let t := h 0 / z
  let d := (h 1 - h 4) / (2 * z)
  let e := (h 2 - h 3) / (2 * z)
  have hscale : Real.sqrt (2 * s₅ * q) = z := by
    rw [show 2 * s₅ * q = z ^ 2 by dsimp [q]; field_simp [sine_pos.ne']]
    exact Real.sqrt_sq hz.le
  refine ⟨q, r, t, d, e, hq, div_pos (add_pos (hp 1) (hp 4)) (by positivity),
    div_pos (hp 0) hz, ?_, ?_, ?_⟩
  · apply (lt_div_iff₀ (by positivity : 0 < 2 * z)).2
    dsimp [z]
    linarith [hp 2]
  · apply (div_lt_iff₀ (by positivity : 0 < 2 * z)).2
    dsimp [z]
    linarith [hp 3]
  · funext i
    unfold liftShape
    rw [hscale]
    fin_cases i <;> norm_num [shape, r, t, d, e] <;> field_simp <;> (try dsimp [z]) <;> ring

/-- The reflection equations in coordinates divided by the mean of supports 2 and 3. -/
private structure ShapeEquations (a b c q r t d e : ℝ) : Prop where
  difference : d = -gap r * e
  otherDifference : e * (height r - gap r * t) = 0
  volume0 : a = q * (t * (2 * r - κ * t))
  volume1 : b = q * (r * (t + 1 - κ * r) - κ * gap r * center r * e ^ 2)
  volume2 : c = q * (center r * (1 - e ^ 2))

private theorem shape_equations {a b c q r t d e : ℝ} (hq : 0 < q) :
    coneVolume_reg5 (liftShape q r t d e) = reg5Reflection a b c ↔
      ShapeEquations a b c q r t d e := by
  let v (i : Fin 5) := shape r t d e i * edgeNumerator_reg5 (shape r t d e) i
  have v0 : v 0 = t * (2 * r - κ * t) := by
    norm_num [v, shape, edgeNumerator_reg5, Fin.reduceAdd]
    left
    ring
  have vd : v 2 - v 3 = 2 * (d + gap r * e) := by
    norm_num [v, shape, edgeNumerator_reg5, gap, Fin.reduceAdd]
    ring
  have vd' (hd : d = -gap r * e) :
      v 1 - v 4 = 2 * (e * (height r - gap r * t)) := by
    norm_num [v, shape, edgeNumerator_reg5, Fin.reduceAdd, hd, gap, height, turning]
    golden_ring
  have vb (hd : d = -gap r * e) :
      v 1 + v 4 = 2 * (r * (t + 1 - κ * r) - κ * gap r * center r * e ^ 2) := by
    norm_num [v, shape, edgeNumerator_reg5, Fin.reduceAdd, hd, gap, center]
    golden_ring
  have vc (hd : d = -gap r * e) : v 2 + v 3 = 2 * (center r * (1 - e ^ 2)) := by
    norm_num [v, shape, edgeNumerator_reg5, Fin.reduceAdd, hd, gap, center]
    ring
  have hv (i : Fin 5) : coneVolume_reg5 (liftShape q r t d e) i = q * v i :=
    liftShape_volume hq r t d e i
  constructor
  · intro h
    have h0 : q * v 0 = a := (hv 0).symm.trans (congrFun h 0)
    have h1 : q * v 1 = b := (hv 1).symm.trans (congrFun h 1)
    have h2 : q * v 2 = c := (hv 2).symm.trans (congrFun h 2)
    have h3 : q * v 3 = c := (hv 3).symm.trans (congrFun h 3)
    have h4 : q * v 4 = b := (hv 4).symm.trans (congrFun h 4)
    have hd : d = -gap r * e := by
      have he : v 2 = v 3 := mul_left_cancel₀ hq.ne' (h2.trans h3.symm)
      linarith [vd]
    refine ⟨hd, ?_, by rw [← v0, h0], ?_, ?_⟩
    · have he : v 1 = v 4 := mul_left_cancel₀ hq.ne' (h1.trans h4.symm)
      linarith [vd' hd]
    · linear_combination (q * vb hd - h1 - h4) / 2
    · linear_combination (q * vc hd - h2 - h3) / 2
  · intro ⟨hd, hd', ha, hb, hc⟩
    have eq1 : v 1 = v 4 := by linarith [vd' hd]
    have eq2 : v 2 = v 3 := by linarith [vd]
    have eqb : q * v 1 = b := by linear_combination (q * (vb hd + eq1) / 2) - hb
    have eqc : q * v 2 = c := by linear_combination (q * (vc hd + eq2) / 2) - hc
    funext i
    rw [hv]
    fin_cases i
    · exact (congrArg (q * ·) v0).trans ha.symm
    · exact eqb
    · exact eqc
    · exact (congrArg (q * ·) eq2.symm).trans eqc
    · exact (congrArg (q * ·) eq1.symm).trans eqb

private def symmetricSupport (b c r : ℝ) := κ * c * r ^ 2 + (b - c) * r + b * (1 - κ)

private def cubic (a b c r : ℝ) :=
  c ^ 2 * r ^ 3 + (-a * c + 2 * b * c * κ - c ^ 2 * (1 + κ)) * r ^ 2 +
    κ * b * (2 * c - b) * r + (1 - 2 * κ) * b ^ 2

private def quartic (a b c r : ℝ) :=
  (b - κ * c * gap r) * numerator r - a * gap r * (r - κ)

private def pitch (b c r : ℝ) := b * gap r - κ * c * r ^ 2

private theorem symmetric_identity (a b c r : ℝ) :
    symmetricSupport b c r * (2 * c * r ^ 2 - κ * symmetricSupport b c r) -
      a * c * r ^ 2 * center r = center r * cubic a b c r := by
  unfold symmetricSupport center cubic
  golden_ring

private theorem asymmetric_area_identity (r : ℝ) :
    height r * (2 * r * gap r - κ * height r) = center r * areaFactor r := by
  unfold height gap center areaFactor numerator turning
  golden_ring

private theorem asymmetric_b_identity (r : ℝ) :
    r * (height r + (1 - κ * r) * gap r) = κ * r ^ 2 * center r := by
  unfold height turning gap center
  golden_ring

private theorem gap_difference (r : ℝ) :
    r ^ 2 - gap r ^ 2 = 4 * κ * (r - κ) := by unfold gap; ring

private theorem pitch_identity {a b c r : ℝ} (hq : quartic a b c r = 0) :
    (a * gap r ^ 2 - c * areaFactor r) * (r - κ) = numerator r * pitch b c r := by
  unfold quartic at hq
  unfold gap numerator turning at hq
  unfold areaFactor pitch gap numerator turning
  linear_combination - (r - 2 * κ) * hq

private def symmetricShape (b c r : ℝ) : Fin 5 → ℝ :=
  liftShape (c / center r) r (symmetricSupport b c r / (c * r)) 0 0

private def asymmetricScale (a r : ℝ) := a * gap r ^ 2 / (center r * areaFactor r)
private def asymmetricE (a c r : ℝ) := Real.sqrt (1 - c * areaFactor r / (a * gap r ^ 2))

private def asymmetricShape (a c r : ℝ) (flip : Bool) : Fin 5 → ℝ :=
  let e := if flip then -asymmetricE a c r else asymmetricE a c r
  liftShape (asymmetricScale a r) r (height r / gap r) (-gap r * e) e

private theorem solve_symmetric {a b c q r t d e : ℝ}
    (hc : 0 < c) (hr : 0 < r) (H : ShapeEquations a b c q r t d e) (he : e = 0) :
    cubic a b c r = 0 ∧ liftShape q r t d e = symmetricShape b c r := by
  subst e
  have hC := center_pos hr
  have hcr : 0 < c * r := mul_pos hc hr
  have hq : q = c / center r := by
    apply (eq_div_iff hC.ne').2
    simpa using H.volume2.symm
  have ht : t * (c * r) = symmetricSupport b c r := by
    have hh := H.volume1
    rw [hq] at hh
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hh
    field_simp [hC.ne'] at hh
    unfold center at hh
    unfold symmetricSupport
    linear_combination -hh
  refine ⟨?_, ?_⟩
  · have hh : a * center r = c * (t * (2 * r - κ * t)) := by
      rw [H.volume0, hq]
      field_simp [hC.ne']
    have hh' := symmetric_identity a b c r
    rw [← ht] at hh'
    have hz : center r * cubic a b c r = 0 := by
      linear_combination -hh' - c * r ^ 2 * hh
    exact (mul_eq_zero.mp hz).resolve_left hC.ne'
  · rw [symmetricShape, ← (eq_div_iff hcr.ne').2 ht, ← hq, H.difference, mul_zero]

private theorem asymmetric_balance {a b c q r t d e : ℝ}
    (H : ShapeEquations a b c q r t d e) (ht : gap r * t = height r) :
    a * gap r ^ 2 = q * center r * areaFactor r ∧
      b * gap r = q * (κ * r ^ 2 * center r - κ * gap r ^ 2 * center r * e ^ 2) := by
  constructor
  · linear_combination gap r ^ 2 * H.volume0 + q * asymmetric_area_identity r +
      q * (2 * r * gap r - κ * (gap r * t + height r)) * ht
  · linear_combination gap r * H.volume1 + q * asymmetric_b_identity r + q * r * ht

private theorem solve_asymmetric {a b c q r t d e : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hr : 0 < r) (ht : 0 < t) (H : ShapeEquations a b c q r t d e) (he : e ≠ 0) :
    1 + κ < r ∧ quartic a b c r = 0 ∧ 0 < pitch b c r ∧
      ∃ flip, liftShape q r t d e = asymmetricShape a c r flip := by
  have hC := center_pos hr
  have hgt : gap r * t = height r :=
    (sub_eq_zero.mp ((mul_eq_zero.mp H.otherDifference).resolve_left he)).symm
  have hM : 0 < gap r := pos_of_mul_pos_left (hgt ▸ height_pos r) ht.le
  obtain ⟨ha', hb'⟩ := asymmetric_balance H hgt
  have hA : 0 < areaFactor r := by
    apply pos_of_mul_pos_right _ (mul_pos hq hC).le
    rw [← ha']
    positivity
  have hU : 0 < numerator r :=
    pos_of_mul_pos_right hA (by positivity : 0 ≤ 4 * κ ^ 2)
  have hr' : 1 + κ < r := by
    have := pos_of_mul_pos_left hU (turning_pos r).le
    linarith
  have hdiff : 0 < r ^ 2 - gap r ^ 2 := by
    rw [gap_difference]
    exact mul_pos (mul_pos (by norm_num) kappa_pos) (by linarith)
  have hp : 0 < pitch b c r := by
    have h : pitch b c r = q * κ * center r * (r ^ 2 - gap r ^ 2) * e ^ 2 := by
      unfold pitch
      linear_combination hb' - κ * r ^ 2 * H.volume2
    rw [h]
    positivity [kappa_pos, sq_pos_of_ne_zero he]
  have hB : (b - κ * c * gap r) * gap r = q * center r * (4 * κ ^ 2 * (r - κ)) := by
    linear_combination hb' - κ * gap r ^ 2 * H.volume2 + q * κ * center r * gap_difference r
  have hQ : quartic a b c r = 0 := by
    have h : gap r * quartic a b c r = 0 := by
      unfold quartic
      linear_combination (norm := (unfold areaFactor; ring))
        numerator r * hB - (r - κ) * ha'
    exact (mul_eq_zero.mp h).resolve_left hM.ne'
  refine ⟨hr', hQ, hp, ?_⟩
  have hscale : q = asymmetricScale a r := by
    apply (eq_div_iff (mul_pos hC hA).ne').2
    linear_combination -ha'
  have he2 : e ^ 2 = 1 - c * areaFactor r / (a * gap r ^ 2) := by
    field_simp [ha.ne', hM.ne']
    linear_combination (e ^ 2 - 1) * ha' + areaFactor r * H.volume2
  have he' : asymmetricE a c r = |e| := by
    unfold asymmetricE
    rw [← he2, Real.sqrt_sq_eq_abs]
  have ht' : t = height r / gap r := (eq_div_iff hM.ne').2 (by linarith [mul_comm t (gap r)])
  rcases le_or_gt 0 e with he0 | he0
  · exact ⟨false, by simp [asymmetricShape, he', abs_of_nonneg he0, hscale, ht', H.difference]⟩
  · exact ⟨true, by simp [asymmetricShape, he', abs_of_neg he0, hscale, ht', H.difference]⟩

private theorem solution_branches {a b c : ℝ} {h : Fin 5 → ℝ}
    (ha : 0 < a) (hc : 0 < c) (H : IsReg5Solution (reg5Reflection a b c) h) :
    (∃ r, 0 < r ∧ cubic a b c r = 0 ∧ h = symmetricShape b c r) ∨
      (∃ r, 1 + κ < r ∧ quartic a b c r = 0 ∧ 0 < pitch b c r ∧
        ∃ flip, h = asymmetricShape a c r flip) := by
  obtain ⟨q, r, t, d, e, hq, hr, ht, -, -, rfl⟩ := coordinates H.1.1
  have eqs := (shape_equations hq).1 H.2
  by_cases he : e = 0
  · exact Or.inl ⟨r, hr, solve_symmetric hc hr eqs he⟩
  · exact Or.inr ⟨r, solve_asymmetric ha hq hr ht eqs he⟩

private theorem asymmetric_b_large {b c r : ℝ}
    (hc : 0 < c) (hr : 1 + κ < r) (hp : 0 < pitch b c r) : 3 * c < b := by
  have hm := gap_pos hr
  have h : κ * r ^ 2 - 8 * κ ^ 2 * gap r = κ * (r - 4 * κ) ^ 2 := by
    unfold gap
    ring
  have h8 : 3 < 8 * κ ^ 2 := by rw [kappa_sq]; linarith [kappa_bounds.2]
  have h' := mul_nonneg hc.le (mul_nonneg kappa_pos.le (sq_nonneg (r - 4 * κ)))
  have h'' := mul_pos (sub_pos.mpr h8) (mul_pos hc hm)
  unfold pitch at hp
  by_contra! hn
  have := mul_nonneg (sub_nonneg.mpr hn) hm.le
  nlinarith only [h', h'', congrArg (c * ·) h, hp, this]


open Polynomial in
private def cubicPoly (a b c : ℝ) : ℝ[X] :=
  C (c ^ 2) * X ^ 3 + C (-a * c + 2 * b * c * κ - c ^ 2 * (1 + κ)) * X ^ 2 +
    C (κ * b * (2 * c - b)) * X + C ((1 - 2 * κ) * b ^ 2)

private theorem cubicPoly_eval (a b c r : ℝ) : (cubicPoly a b c).eval r = cubic a b c r := by
  simp [cubicPoly, cubic]

open Polynomial in
private theorem cubicPoly_degree {a b c : ℝ} (hc : 0 < c) :
    (cubicPoly a b c).natDegree = 3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold cubicPoly
    compute_degree
  · norm_num only [cubicPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    simpa using (pow_ne_zero 2 hc.ne')

private theorem cubic_positive_unique {a b c x y : ℝ} (hb : 3 * c < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hpx : cubic a b c x = 0) (hpy : cubic a b c y = 0) :
    x = y := by
  have h : (y - x) * (c ^ 2 * x ^ 2 * y ^ 2 + κ * b * (b - 2 * c) * x * y +
      (2 * κ - 1) * b ^ 2 * (x + y)) = 0 := by
    unfold cubic at hpx hpy
    linear_combination x ^ 2 * hpy - y ^ 2 * hpx
  have hb' : 0 < b := by linarith
  have hb'' : 0 < b - 2 * c := by linarith
  have hk : 0 < 2 * κ - 1 := by linarith [kappa_bounds.1]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (by positivity [kappa_pos]))).symm

open Polynomial in
private def polynomial4 (A B C₂ D E : ℝ) : ℝ[X] :=
  C A * X ^ 4 + C B * X ^ 3 + C C₂ * X ^ 2 + C D * X + C E

open Polynomial in
private theorem polynomial4_degree {A B C₂ D E : ℝ} (hA : A ≠ 0) :
    (polynomial4 A B C₂ D E).natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold polynomial4
    compute_degree
  · norm_num only [polynomial4, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    simpa using hA

open Polynomial in
/-- Three distinct positive roots force a fourth positive root when both end coefficients
are negative. Vieta then forces the indicated signs on the intervening coefficients. -/
private theorem viete_quartic {A B C₂ D E x y z : ℝ}
    (hA : A < 0) (hE : E < 0)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (rx : IsRoot (polynomial4 A B C₂ D E) x)
    (ry : IsRoot (polynomial4 A B C₂ D E) y)
    (rz : IsRoot (polynomial4 A B C₂ D E) z) :
    0 < B ∧ C₂ < 0 ∧ 0 < D := by
  let p := polynomial4 A B C₂ D E
  have hd : p.natDegree = 4 := polynomial4_degree hA.ne
  have hn : p ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨p₁, h₁⟩ := dvd_iff_isRoot.mpr (show IsRoot p x from rx)
  have root₁ (u : ℝ) (hu : x ≠ u) (hru : IsRoot p u) : IsRoot p₁ u := by
    rw [IsRoot, h₁, eval_mul, eval_sub, eval_X, eval_C] at hru
    exact (mul_eq_zero.mp hru).resolve_left (sub_ne_zero.mpr hu.symm)
  obtain ⟨p₂, h₂⟩ := dvd_iff_isRoot.mpr (root₁ y hxy ry)
  have rz₂ := root₁ z hxz rz
  rw [IsRoot, h₂, eval_mul, eval_sub, eval_X, eval_C] at rz₂
  obtain ⟨p₃, h₃⟩ := dvd_iff_isRoot.mpr
    (show IsRoot p₂ z from (mul_eq_zero.mp rz₂).resolve_left (sub_ne_zero.mpr hyz.symm))
  have hfact : p = (X - C x) * ((X - C y) * ((X - C z) * p₃)) := by rw [h₁, h₂, h₃]
  have hn₃ : p₃ ≠ 0 := by intro h; exact hn (by simp [hfact, h])
  have hdeg_factor (u : ℝ) (q : ℝ[X]) (hq : q ≠ 0) :
      ((X - C u) * q).natDegree = 1 + q.natDegree := by
    rw [natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C]
  have hz₃ := mul_ne_zero (X_sub_C_ne_zero z) hn₃
  have hy₂ := mul_ne_zero (X_sub_C_ne_zero y) hz₃
  have hn' : p₃.natDegree = 1 := by
    rw [hfact, hdeg_factor x _ hy₂, hdeg_factor y _ hz₃, hdeg_factor z _ hn₃] at hd
    omega
  obtain ⟨A', E', hp₃⟩ := exists_eq_X_add_C_of_natDegree_le_one hn'.le
  have h4 : p = (X - C x) * ((X - C y) * ((X - C z) * (C A' * X + C E'))) := by
    rw [hfact, hp₃]
  have hCoeffs : p = polynomial4 A'
      (E' - A' * (x + y + z))
      (A' * (x*y + x*z + y*z) - E' * (x + y + z))
      (E' * (x*y + x*z + y*z) - A' * (x*y*z))
      (-E' * (x*y*z)) := by
    rw [h4]
    simp only [polynomial4, map_add, map_sub, map_mul, map_neg]
    ring
  have c4 := congrArg (fun q : ℝ[X] => q.coeff 4) hCoeffs
  have c3 := congrArg (fun q : ℝ[X] => q.coeff 3) hCoeffs
  have c2 := congrArg (fun q : ℝ[X] => q.coeff 2) hCoeffs
  have c1 := congrArg (fun q : ℝ[X] => q.coeff 1) hCoeffs
  have c0 := congrArg (fun q : ℝ[X] => q.coeff 0) hCoeffs
  simp only [p, polynomial4, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at c4 c3 c2 c1 c0
  norm_num at c4 c3 c2 c1 c0
  have hA' : A' < 0 := c4 ▸ hA
  have hE' : 0 < E' := by
    rcases le_or_gt E' 0 with h | h
    · have := mul_nonneg (neg_nonneg.mpr h) (mul_pos (mul_pos hx hy) hz).le
      linarith
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [c3]; exact sub_pos.mpr (lt_trans (mul_neg_of_neg_of_pos hA' (by positivity)) hE')
  · rw [c2]; exact sub_neg.mpr (lt_trans (mul_neg_of_neg_of_pos hA' (by positivity))
      (mul_pos hE' (by positivity)))
  · rw [c1]; exact sub_pos.mpr (lt_trans (mul_neg_of_neg_of_pos hA' (by positivity))
      (mul_pos hE' (by positivity)))

private def shiftedQuartic (a b c : ℝ) : Polynomial ℝ :=
  let B := b - κ ^ 3 * c
  polynomial4 (-κ * c) (B - 2 * κ * c) (2 * B - c - a)
    ((1 + κ) * B - (1 + κ ^ 2) * a) (-κ ^ 2 * a)

private theorem shiftedQuartic_eval (a b c w : ℝ) :
    (shiftedQuartic a b c).eval w = quartic a b c (w + 1 + κ) := by
  simp [shiftedQuartic, polynomial4, quartic, gap, numerator, turning]
  golden_ring

private theorem quartic_no_three {a b c x y z : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : 1 + κ < x) (hy : 1 + κ < y) (hz : 1 + κ < z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (rx : quartic a b c x = 0) (ry : quartic a b c y = 0) (rz : quartic a b c z = 0) :
    False := by
  let B := b - κ ^ 3 * c
  have roots (r : ℝ) (hr : quartic a b c r = 0) :
      (shiftedQuartic a b c).IsRoot (r - (1 + κ)) := by
    unfold Polynomial.IsRoot
    rw [shiftedQuartic_eval, show r - (1 + κ) + 1 + κ = r by ring, hr]
  obtain ⟨h₃, h₂, h₁⟩ := viete_quartic
    (A := -κ * c) (B := B - 2 * κ * c) (C₂ := 2 * B - c - a)
    (D := (1 + κ) * B - (1 + κ ^ 2) * a) (E := -κ ^ 2 * a)
    (by nlinarith [mul_pos kappa_pos hc]) (by nlinarith [mul_pos (sq_pos_of_pos kappa_pos) ha])
    (sub_pos.mpr hx) (sub_pos.mpr hy) (sub_pos.mpr hz)
    (by intro he; apply hxy; linarith) (by intro he; apply hxz; linarith)
    (by intro he; apply hyz; linarith) (roots x rx) (roots y ry) (roots z rz)
  have hB : 2 * κ * c < B := sub_pos.mp h₃
  have hA : 2 * B - c < a := sub_neg.mp h₂
  have h₁' : (1 + κ) * B - (1 + κ ^ 2) * a < (2 - κ) * c - 3 * κ ^ 2 * B := by
    have hm := mul_pos (sub_pos.mpr hA) (show 0 < 1 + κ ^ 2 by positivity)
    nlinarith only [hm, kappa_sq, congrArg (c * ·) kappa_sq, congrArg (B * ·) kappa_sq]
  have h₁'' : (2 - κ) * c - 3 * κ ^ 2 * B < (8 - 13 * κ) * c := by
    have hm := mul_pos (sub_pos.mpr hB) (show 0 < 3 * κ ^ 2 by positivity [kappa_pos])
    nlinarith only [hm, congrArg (c * ·) kappa_cube]
  have hneg : (8 - 13 * κ) * c < 0 :=
    mul_neg_of_neg_of_pos (by linarith [kappa_bounds.1]) hc
  exact (lt_trans h₁ (lt_trans h₁' (lt_trans h₁'' hneg))).false

private def symmetricRoots (a b c : ℝ) : Finset ℝ := by
  classical
  exact (cubicPoly a b c).roots.toFinset.filter (0 < ·)

private def asymmetricRoots (a b c : ℝ) : Finset ℝ := by
  classical
  exact (((shiftedQuartic a b c).roots.toFinset.filter (0 < ·)).image
    (fun w => w + 1 + κ)).filter (fun r => 0 < pitch b c r)

private theorem mem_symmetricRoots {a b c r : ℝ} (hc : 0 < c) :
    r ∈ symmetricRoots a b c ↔ 0 < r ∧ cubic a b c r = 0 := by
  have hn : cubicPoly a b c ≠ 0 := by
    intro he
    have := cubicPoly_degree (a := a) (b := b) hc
    simp [he] at this
  simp [symmetricRoots, Polynomial.mem_roots hn, Polynomial.IsRoot, cubicPoly_eval, and_comm]

private theorem mem_asymmetricRoots {a b c r : ℝ} (hc : 0 < c) :
    r ∈ asymmetricRoots a b c ↔
      1 + κ < r ∧ quartic a b c r = 0 ∧ 0 < pitch b c r := by
  have hdeg : (shiftedQuartic a b c).natDegree = 4 :=
    polynomial4_degree (mul_ne_zero (neg_ne_zero.mpr kappa_pos.ne') hc.ne')
  have hn : shiftedQuartic a b c ≠ 0 := by
    intro h
    simp [h] at hdeg
  simp only [asymmetricRoots, Finset.mem_filter, Finset.mem_image, Multiset.mem_toFinset,
    Polynomial.mem_roots hn, Polynomial.IsRoot, shiftedQuartic_eval]
  constructor
  · rintro ⟨⟨w, ⟨hr, hw⟩, rfl⟩, hp⟩
    exact ⟨by linarith, hr, hp⟩
  · rintro ⟨hr, hw, hp⟩
    refine ⟨⟨r - (1 + κ), ⟨?_, sub_pos.mpr hr⟩, by ring⟩, hp⟩
    rwa [show r - (1 + κ) + 1 + κ = r by ring]

private theorem symmetricRoots_card {a b c : ℝ} (hc : 0 < c) :
    (symmetricRoots a b c).card ≤ 3 := by
  calc
    _ ≤ (cubicPoly a b c).roots.toFinset.card := Finset.card_filter_le _ _
    _ ≤ (cubicPoly a b c).roots.card := Multiset.toFinset_card_le _
    _ ≤ (cubicPoly a b c).natDegree := Polynomial.card_roots' _
    _ = 3 := cubicPoly_degree hc

private theorem symmetricRoots_card_of_asymmetric {a b c : ℝ} (hc : 0 < c)
    (has : (asymmetricRoots a b c).Nonempty) : (symmetricRoots a b c).card ≤ 1 := by
  obtain ⟨r, hr⟩ := has
  obtain ⟨hr, -, hp⟩ := (mem_asymmetricRoots hc).mp hr
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨hx, hpx⟩ := (mem_symmetricRoots hc).mp hx
  obtain ⟨hy, hpy⟩ := (mem_symmetricRoots hc).mp hy
  exact cubic_positive_unique (asymmetric_b_large hc hr hp) hc hx hy hpx hpy

private theorem asymmetricRoots_card {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (asymmetricRoots a b c).card ≤ 2 := by
  by_contra! h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨hx, hpx, -⟩ := (mem_asymmetricRoots hc).mp hx
  obtain ⟨hy, hpy, -⟩ := (mem_asymmetricRoots hc).mp hy
  obtain ⟨hz, hpz, -⟩ := (mem_asymmetricRoots hc).mp hz
  exact quartic_no_three ha hc hx hy hz hxy hxz hyz hpx hpy hpz

private def candidateSupports (a b c : ℝ) : Finset (Fin 5 → ℝ) := by
  classical
  exact (symmetricRoots a b c).image (symmetricShape b c) ∪
    ((asymmetricRoots a b c) ×ˢ (Finset.univ : Finset Bool)).image
      (fun p => asymmetricShape a c p.1 p.2)

private theorem solution_mem_candidates {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {h : Fin 5 → ℝ} (hh : IsReg5Solution (reg5Reflection a b c) h) :
    h ∈ candidateSupports a b c := by
  classical
  rw [candidateSupports, Finset.mem_union]
  rcases solution_branches ha hc hh with ⟨r, hr, hp, rfl⟩ | ⟨r, hr, hp, hP, flip, rfl⟩
  · exact Or.inl (Finset.mem_image_of_mem _ ((mem_symmetricRoots hc).2 ⟨hr, hp⟩))
  · refine Or.inr (Finset.mem_image.mpr ⟨(r, flip), ?_, rfl⟩)
    exact Finset.mem_product.mpr ⟨(mem_asymmetricRoots hc).2 ⟨hr, hp, hP⟩,
      Finset.mem_univ flip⟩

private theorem candidateSupports_card {a b c : ℝ} :
    (candidateSupports a b c).card ≤
      (symmetricRoots a b c).card + 2 * (asymmetricRoots a b c).card := by
  classical
  unfold candidateSupports
  refine Finset.card_union_le _ _ |>.trans (Nat.add_le_add Finset.card_image_le ?_)
  exact Finset.card_image_le.trans (by rw [Finset.card_product]; simp [Nat.mul_comm])

/-- When `a` and `c` are positive, the target `(a,b,c,c,b)` has at most five convex
support vectors, including at targets with singular solutions. -/
theorem regular_pentagon_reflection_card_le_five (a b c : ℝ)
    (ha : 0 < a) (hc : 0 < c) :
    ∃ S : Finset (Fin 5 → ℝ), S.card ≤ 5 ∧
      ∀ h, IsReg5Solution (reg5Reflection a b c) h ↔ h ∈ S := by
  classical
  let S := (candidateSupports a b c).filter (IsReg5Solution (reg5Reflection a b c))
  refine ⟨S, ?_, fun h => ?_⟩
  · apply (Finset.card_filter_le _ _).trans (candidateSupports_card.trans ?_)
    by_cases has : (asymmetricRoots a b c).Nonempty
    · have hs := symmetricRoots_card_of_asymmetric hc has
      have hq := asymmetricRoots_card (b := b) ha hc
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp has, Finset.card_empty, mul_zero, add_zero]
      exact (symmetricRoots_card hc).trans (by decide)
  · simp only [S, Finset.mem_filter]
    exact ⟨fun h => ⟨solution_mem_candidates ha hc h, h⟩, And.right⟩


private theorem liftShape_solution {a b c q r t d e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hq : 0 < q) (ht : 0 < t) (hr : |d| < r) (he : |e| < 1)
    (H : ShapeEquations a b c q r t d e) :
    IsReg5Solution (reg5Reflection a b c) (liftShape q r t d e) := by
  apply convex_of_positive_volume _ (reflection_pos ha hb hc) ((shape_equations hq).2 H)
  have hz := Real.sqrt_pos.2 (show 0 < 2 * s₅ * q by positivity [sine_pos])
  obtain ⟨hd₁, hd₂⟩ := abs_lt.mp hr
  obtain ⟨he₁, he₂⟩ := abs_lt.mp he
  intro i
  apply mul_pos hz
  fin_cases i <;> norm_num [shape] <;> linarith

private theorem symmetricShape_solution {a b c r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (hroot : cubic a b c r = 0) :
    IsReg5Solution (reg5Reflection a b c) (symmetricShape b c r) := by
  have hC := center_pos hr
  have hcr := mul_pos hc hr
  have hh := symmetric_identity a b c r
  rw [hroot, mul_zero] at hh
  let t := symmetricSupport b c r / (c * r)
  let q := c / center r
  have hq : 0 < q := div_pos hc hC
  have ht : 0 < t := by
    apply div_pos _ hcr
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos kappa_pos.le h
    have hf : 0 < 2 * c * r ^ 2 - κ * symmetricSupport b c r :=
      sub_pos.mpr (hn.trans_lt (by positivity))
    linarith only [hh, mul_nonpos_of_nonpos_of_nonneg h hf.le,
      show 0 < a * c * r ^ 2 * center r by positivity]
  apply liftShape_solution ha hb hc hq ht (by simpa using hr) (by norm_num)
  refine ⟨by ring, by ring, ?_, ?_, ?_⟩
  · dsimp [q, t]
    field_simp [hC.ne', hc.ne', hr.ne']
    linear_combination -hh
  · dsimp [q, t]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    field_simp [hC.ne', hc.ne', hr.ne']
    unfold symmetricSupport center
    ring
  · dsimp [q]
    field_simp [hC.ne']
    ring

private theorem asymmetric_radical {a b c r : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hr : 1 + κ < r) (hQ : quartic a b c r = 0) (hp : 0 < pitch b c r) :
    0 < 1 - c * areaFactor r / (a * gap r ^ 2) ∧
      1 - c * areaFactor r / (a * gap r ^ 2) < 1 := by
  have hM := gap_pos hr
  have hA := areaFactor_pos hr
  have hD : 0 < a * gap r ^ 2 := by positivity
  have hU : 0 < numerator r := mul_pos (by linarith) (turning_pos r)
  have hv := pitch_identity hQ
  have hx : 0 < a * gap r ^ 2 - c * areaFactor r := by
    apply pos_of_mul_pos_left _ (show 0 ≤ r - κ by linarith)
    rw [hv]
    exact mul_pos hU hp
  constructor
  · exact sub_pos.mpr ((div_lt_one hD).2 (sub_pos.mp hx))
  · have := div_pos (mul_pos hc hA) hD
    linarith

private theorem asymmetricShape_solution {a b c r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hr : 1 + κ < r) (hQ : quartic a b c r = 0) (hp : 0 < pitch b c r)
    (flip : Bool) : IsReg5Solution (reg5Reflection a b c) (asymmetricShape a c r flip) := by
  have hr' : 0 < r := by linarith [kappa_pos]
  have hM := gap_pos hr
  have hA := areaFactor_pos hr
  have hU : 0 < numerator r := mul_pos (by linarith) (turning_pos r)
  have hC := center_pos hr'
  let t := height r / gap r
  let q := asymmetricScale a r
  let e := if flip then -asymmetricE a c r else asymmetricE a c r
  have hq : 0 < q := div_pos (by positivity) (mul_pos hC hA)
  have ht : 0 < t := div_pos (height_pos r) hM
  have hgt : gap r * t = height r := by dsimp [t]; field_simp [hM.ne']
  have hrad := asymmetric_radical ha hc hr hQ hp
  have heSq : e ^ 2 = 1 - c * areaFactor r / (a * gap r ^ 2) := by
    cases flip <;> simp [e, asymmetricE, Real.sq_sqrt hrad.1.le]
  have heAbs : |e| < 1 := by
    by_contra! h
    have hs := sq_abs e
    have hm := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ |e| + 1 by positivity)
    nlinarith only [hm, hs, heSq, hrad.2]
  have hdAbs : |-gap r * e| < r := by
    rw [abs_mul, abs_neg, abs_of_pos hM]
    calc
      _ < gap r * 1 := mul_lt_mul_of_pos_left heAbs hM
      _ < r := by unfold gap; linarith [kappa_pos]
  have ha' : a * gap r ^ 2 = q * center r * areaFactor r := by
    dsimp [q, asymmetricScale]
    field_simp [hC.ne', hA.ne']
  have hc' : c = q * (center r * (1 - e ^ 2)) := by
    rw [heSq]
    dsimp [q, asymmetricScale]
    field_simp [ha.ne', hC.ne', hA.ne', hM.ne']
    ring
  have hb' : b * gap r - κ * c * gap r ^ 2 =
      q * center r * (4 * κ ^ 2 * (r - κ)) := by
    have H : numerator r * (b * gap r - κ * c * gap r ^ 2 -
        q * center r * (4 * κ ^ 2 * (r - κ))) = 0 := by
      unfold quartic at hQ
      linear_combination (norm := (unfold areaFactor; ring))
        gap r * hQ + (r - κ) * ha'
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hU.ne')
  apply liftShape_solution ha hb hc hq ht hdAbs heAbs
  refine ⟨rfl, by rw [hgt, sub_self, mul_zero], ?_, ?_, hc'⟩
  · apply (mul_right_cancel₀ (pow_ne_zero 2 hM.ne'))
    linear_combination ha' - q * asymmetric_area_identity r -
      q * (2 * r * gap r - κ * (gap r * t + height r)) * hgt
  · apply (mul_right_cancel₀ hM.ne')
    linear_combination hb' + κ * gap r ^ 2 * hc' - q * asymmetric_b_identity r -
      q * r * hgt - q * κ * center r * gap_difference r

private theorem ratio_liftShape {q : ℝ} (hq : 0 < q) (r t d e : ℝ) :
    ((liftShape q r t d e) 1 + (liftShape q r t d e) 4) /
      ((liftShape q r t d e) 2 + (liftShape q r t d e) 3) = r := by
  have hz : Real.sqrt (2 * s₅ * q) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity [sine_pos])).ne'
  simp [liftShape, shape]
  rw [show Real.sqrt (2 * s₅ * q) * (1 + e) + Real.sqrt (2 * s₅ * q) * (1 - e) =
      2 * Real.sqrt (2 * s₅ * q) by ring]
  field_simp
  ring

private theorem liftShape_compare (q r t d e : ℝ) :
    (liftShape q r t d e) 2 - (liftShape q r t d e) 3 =
      2 * Real.sqrt (2 * s₅ * q) * e := by
  norm_num [liftShape, shape]
  ring

private theorem exists_root_between {f : ℝ → ℝ} (hf : Continuous f) {l u : ℝ}
    (hlu : l ≤ u) (hl : f l ≤ 0) (hu : 0 ≤ f u) :
    ∃ x ∈ Set.Icc l u, f x = 0 :=
  intermediate_value_Icc hlu hf.continuousOn ⟨hl, hu⟩

open Inclusion in
set_option hygiene false in
local macro "certify_interval" : tactic =>
  `(tactic| (
    obtain ⟨klo, khi⟩ := kappa_bounds
    try simp only [pow_succ, pow_zero, mul_one]
    inclusion [core, interval_dyadic_real, prec := 52]))

private def symmetricLo : ℝ := 4.852956
private def symmetricHi : ℝ := 4.852957
private def firstLo : ℝ := 3.906955
private def firstHi : ℝ := 3.906956
private def secondLo : ℝ := 4.705502
private def secondHi : ℝ := 4.705503

private theorem control_roots :
    (∃ r ∈ Set.Icc symmetricLo symmetricHi, cubic 7 4 1 r = 0) ∧
    (∃ r ∈ Set.Icc firstLo firstHi, quartic 7 4 1 r = 0) ∧
    (∃ r ∈ Set.Icc secondLo secondHi, quartic 7 4 1 r = 0) := by
  have hc : Continuous (cubic 7 4 1) := by unfold cubic; fun_prop
  have hq : Continuous (quartic 7 4 1) := by unfold quartic gap numerator turning; fun_prop
  refine ⟨exists_root_between hc (by norm_num [symmetricLo, symmetricHi]) ?_ ?_,
    exists_root_between hq (by norm_num [firstLo, firstHi]) ?_ ?_, ?_⟩
  · unfold cubic symmetricLo; certify_interval
  · unfold cubic symmetricHi; certify_interval
  · unfold quartic numerator gap turning firstLo; certify_interval
  · unfold quartic numerator gap turning firstHi; certify_interval
  · obtain ⟨r, hr, he⟩ := exists_root_between (f := fun r => -quartic 7 4 1 r) hq.neg
      (by norm_num [secondLo, secondHi] : secondLo ≤ secondHi)
      (by unfold quartic numerator gap turning secondLo; certify_interval)
      (by unfold quartic numerator gap turning secondHi; certify_interval)
    exact ⟨r, hr, neg_eq_zero.mp he⟩


private def cyclicMatrix (x d : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![d 0, x 0, 0, 0, x 0;
     x 1, d 1, x 1, 0, 0;
     0, x 2, d 2, x 2, 0;
     0, 0, x 3, d 3, x 3;
     x 4, 0, 0, x 4, d 4]

/-- The five diagonal terms, adjacent transpositions, disjoint transposition pairs,
and the two oriented cycles account for all nonzero determinant terms. -/
private def cyclicDet (x d : Fin 5 → ℝ) : ℝ :=
  d 0 * d 1 * d 2 * d 3 * d 4
    - x 0 * x 1 * d 2 * d 3 * d 4 - x 1 * x 2 * d 3 * d 4 * d 0
    - x 2 * x 3 * d 4 * d 0 * d 1 - x 3 * x 4 * d 0 * d 1 * d 2
    - x 4 * x 0 * d 1 * d 2 * d 3
    + d 0 * x 1 * x 2 * x 3 * x 4 + d 1 * x 2 * x 3 * x 4 * x 0
    + d 2 * x 3 * x 4 * x 0 * x 1 + d 3 * x 4 * x 0 * x 1 * x 2
    + d 4 * x 0 * x 1 * x 2 * x 3 + 2 * x 0 * x 1 * x 2 * x 3 * x 4

private theorem cyclicMatrix_det (x d : Fin 5 → ℝ) : (cyclicMatrix x d).det = cyclicDet x d := by
  norm_num [cyclicMatrix, cyclicDet, Matrix.det_succ_row_zero, Matrix.det_fin_one,
    Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove, Fin.castSucc, Fin.succ]
  ring

private def diagonal (x : Fin 5 → ℝ) (i : Fin 5) :=
  x (i + 4) + x (i + 1) - 2 * κ * x i

private theorem jac_liftShape (q r t d e : ℝ) :
    coneVolumeJac_reg5 (liftShape q r t d e) =
      (Real.sqrt (2 * s₅ * q) / (2 * s₅)) •
        cyclicMatrix (shape r t d e) (diagonal (shape r t d e)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coneVolumeJac_reg5, liftShape, edgeNumerator_reg5, cyclicMatrix, diagonal,
      Pi.single_apply, Matrix.smul_apply, Fin.reduceAdd] <;> ring

private def shapeDet (r t d e : ℝ) : ℝ :=
  cyclicDet (shape r t d e) (diagonal (shape r t d e))

private theorem det_liftShape (q r t d e : ℝ) :
    (coneVolumeJac_reg5 (liftShape q r t d e)).det =
      (Real.sqrt (2 * s₅ * q) / (2 * s₅)) ^ 5 * shapeDet r t d e := by
  rw [jac_liftShape, Matrix.det_smul, cyclicMatrix_det]
  rfl

private theorem shapeDet_reflect (r t d e : ℝ) : shapeDet r t (-d) (-e) = shapeDet r t d e := by
  norm_num [shapeDet, cyclicDet, shape, diagonal, Fin.reduceAdd]
  ring

private theorem jacScale_pos {q : ℝ} (hq : 0 < q) :
    0 < (Real.sqrt (2 * s₅ * q) / (2 * s₅)) ^ 5 := by positivity [sine_pos]

private theorem symmetric_det_pos {r : ℝ} (hr : r ∈ Set.Icc symmetricLo symmetricHi) :
    0 < (coneVolumeJac_reg5 (symmetricShape 4 1 r)).det := by
  obtain ⟨hlo, hhi⟩ := hr
  unfold symmetricLo at hlo
  unfold symmetricHi at hhi
  have hr0 : 0 < r := by linarith
  let t := symmetricSupport 4 1 r / (1 * r)
  have htlo : 6.31412 ≤ t := by
    apply (le_div_iff₀ (mul_pos one_pos hr0)).2
    unfold symmetricSupport
    certify_interval
  have hthi : t ≤ 6.31413 := by
    apply (div_le_iff₀ (mul_pos one_pos hr0)).2
    unfold symmetricSupport
    certify_interval
  have hdet : 0 < shapeDet r t 0 0 := by
    norm_num [shapeDet, cyclicDet, shape, diagonal, Fin.reduceAdd]
    certify_interval
  rw [symmetricShape, det_liftShape]
  exact mul_pos (jacScale_pos (div_pos one_pos (center_pos hr0))) hdet

private theorem asymmetric_det_sign {r : ℝ}
    (hr : r ∈ Set.Icc firstLo firstHi ∨ r ∈ Set.Icc secondLo secondHi) (flip : Bool) :
    if r < 4 then 0 < (coneVolumeJac_reg5 (asymmetricShape 7 1 r flip)).det
    else (coneVolumeJac_reg5 (asymmetricShape 7 1 r flip)).det < 0 := by
  let t := height r / gap r
  let e := asymmetricE 7 1 r
  have hr' : 1 + κ < r := by
    rcases hr with ⟨hlo, -⟩ | ⟨hlo, -⟩ <;>
      simp only [firstLo, secondLo] at hlo <;> linarith [kappa_bounds.2]
  have hm := gap_pos hr'
  have hq : 0 < asymmetricScale 7 r := by
    apply div_pos (by positivity) (mul_pos (center_pos ?_) (areaFactor_pos hr'))
    linarith [kappa_pos]
  have hflip : (coneVolumeJac_reg5 (asymmetricShape 7 1 r flip)).det =
      (Real.sqrt (2 * s₅ * asymmetricScale 7 r) / (2 * s₅)) ^ 5 *
        shapeDet r t (-gap r * e) e := by
    cases flip
    · exact det_liftShape _ _ _ _ _
    · unfold asymmetricShape
      simp only [ite_true, det_liftShape]
      rw [show -gap r * (-e) = -(-gap r * e) by ring, shapeDet_reflect]
  rw [hflip]
  have hrad (l u : ℝ) (hl : l ^ 2 ≤ 1 - 1 * areaFactor r / (7 * gap r ^ 2))
      (hu : 1 - 1 * areaFactor r / (7 * gap r ^ 2) ≤ u ^ 2) (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) :
      l ≤ e ∧ e ≤ u := by
    have hs := Real.sq_sqrt ((sq_nonneg l).trans hl)
    have he0 : 0 ≤ e := Real.sqrt_nonneg _
    change e ^ 2 = _ at hs
    constructor <;> nlinarith only [hs, hl, hu, hl0, hu0, he0]
  have heRange (l u : ℝ) (hl0 : 0 ≤ l) (hu0 : 0 ≤ u)
      (hl : areaFactor r ≤ (1 - l ^ 2) * (7 * gap r ^ 2))
      (hu : (1 - u ^ 2) * (7 * gap r ^ 2) ≤ areaFactor r) : l ≤ e ∧ e ≤ u := by
    have hh : 0 < 7 * gap r ^ 2 := by positivity
    apply hrad l u _ _ hl0 hu0
    · have h := (div_le_iff₀ hh).2 hl
      simp only [one_mul]
      linarith
    · have h := (le_div_iff₀ hh).2 hu
      simp only [one_mul]
      linarith
  rcases hr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · unfold firstLo at hlo
    unfold firstHi at hhi
    have htlo : 5.29204 ≤ t := by
      apply (le_div_iff₀ hm).2
      unfold gap height turning
      certify_interval
    have hthi : t ≤ 5.29207 := by
      apply (div_le_iff₀ hm).2
      unfold gap height turning
      certify_interval
    have ⟨helo, hehi⟩ := heRange 0.44624 0.44631 (by norm_num) (by norm_num)
      (by unfold areaFactor numerator gap turning; certify_interval)
      (by unfold areaFactor numerator gap turning; certify_interval)
    have hd : 0 < shapeDet r t (-gap r * e) e := by
      norm_num [shapeDet, cyclicDet, shape, diagonal, gap, Fin.reduceAdd]
      certify_interval
    rw [ite_eq_left (by linarith)]
    exact mul_pos (jacScale_pos hq) hd
  · unfold secondLo at hlo
    unfold secondHi at hhi
    have htlo : 6.17258 ≤ t := by
      apply (le_div_iff₀ hm).2
      unfold gap height turning
      certify_interval
    have hthi : t ≤ 6.17261 := by
      apply (div_le_iff₀ hm).2
      unfold gap height turning
      certify_interval
    have ⟨helo, hehi⟩ := heRange 0.17325 0.17336 (by norm_num) (by norm_num)
      (by unfold areaFactor numerator gap turning; certify_interval)
      (by unfold areaFactor numerator gap turning; certify_interval)
    have hd : shapeDet r t (-gap r * e) e < 0 := by
      norm_num [shapeDet, cyclicDet, shape, diagonal, gap, Fin.reduceAdd]
      certify_interval
    rw [ite_eq_right (by linarith)]
    exact mul_neg_of_pos_of_neg (jacScale_pos hq) hd


private theorem symmetricShape_ratio {r : ℝ} (hr : 0 < r) :
    let h := symmetricShape 4 1 r
    (h 1 + h 4) / (h 2 + h 3) = r :=
  ratio_liftShape (div_pos one_pos (center_pos hr)) _ _ _ _

private theorem asymmetricScale_pos {a r : ℝ} (ha : 0 < a) (hr : 1 + κ < r) :
    0 < asymmetricScale a r :=
  div_pos (mul_pos ha (sq_pos_of_pos (gap_pos hr)))
    (mul_pos (center_pos (by linarith [kappa_pos])) (areaFactor_pos hr))

private theorem asymmetricShape_ratio {r : ℝ} (hr : 1 + κ < r) (flip : Bool) :
    let h := asymmetricShape 7 1 r flip
    (h 1 + h 4) / (h 2 + h 3) = r :=
  ratio_liftShape (asymmetricScale_pos (by norm_num) hr) _ _ _ _

private theorem asymmetricShape_ne {r : ℝ} (hr : 1 + κ < r)
    (hQ : quartic 7 4 1 r = 0) (hp : 0 < pitch 4 1 r) :
    asymmetricShape 7 1 r false ≠ asymmetricShape 7 1 r true := by
  have he := Real.sqrt_pos.2 (asymmetric_radical (by norm_num) one_pos hr hQ hp).1
  have hz := Real.sqrt_pos.2 (show 0 < 2 * s₅ * asymmetricScale 7 r by
    positivity [sine_pos, asymmetricScale_pos (by norm_num : (0 : ℝ) < 7) hr])
  intro heq
  have h := congrArg (fun f : Fin 5 → ℝ => f 2 - f 3) heq
  change liftShape _ _ _ _ _ 2 - liftShape _ _ _ _ _ 3 =
    liftShape _ _ _ _ _ 2 - liftShape _ _ _ _ _ 3 at h
  rw [liftShape_compare, liftShape_compare] at h
  have hh : 0 < 2 * Real.sqrt (2 * s₅ * asymmetricScale 7 r) * asymmetricE 7 1 r :=
    mul_pos (mul_pos (by norm_num) hz) he
  change 2 * Real.sqrt (2 * s₅ * asymmetricScale 7 r) * asymmetricE 7 1 r =
    2 * Real.sqrt (2 * s₅ * asymmetricScale 7 r) * (-asymmetricE 7 1 r) at h
  linarith only [h, hh]

/-- Exactly five convex supports realize `(7,4,1,1,4)`. The vertex, edge-length and
derivative identities certify the solutions, whose Jacobian signs are `(+,+,+,-,-)`. -/
theorem regular_pentagon_five_nonsingular_solutions :
    2 * Real.cos (2 * Real.pi / 5) = κ ∧ Real.sin (2 * Real.pi / 5) = s₅ ∧
    ∃ H : Fin 5 → (Fin 5 → ℝ), Function.Injective H ∧
      (∀ h, IsReg5Solution (reg5Reflection 7 4 1) h ↔ h ∈ Set.range H) ∧
      (∀ k, (∀ i, reg5Vertex (H k) i ∈ reg5SupportPolygon (H k)) ∧
        (∀ i, let p := reg5Vertex (H k) i
              let q := reg5Vertex (H k) (i + 4)
              edgeLength_reg5 (H k) i = Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) ∧
        (∀ i j, coneVolumeJac_reg5 (H k) i j =
          fderiv ℝ coneVolume_reg5 (H k) (Pi.single j 1) i)) ∧
      (∀ i : Fin 3, 0 < (coneVolumeJac_reg5 (H (Fin.castLE (by decide) i))).det) ∧
      (coneVolumeJac_reg5 (H 3)).det < 0 ∧ (coneVolumeJac_reg5 (H 4)).det < 0 := by
  classical
  obtain ⟨⟨r₀, h₀, hp₀⟩, ⟨r₁, h₁, hp₁⟩, ⟨r₂, h₂, hp₂⟩⟩ := control_roots
  have l₀ := h₀.1
  have u₀ := h₀.2
  have l₁ := h₁.1
  have u₁ := h₁.2
  have l₂ := h₂.1
  have u₂ := h₂.2
  simp only [symmetricLo, symmetricHi, firstLo, firstHi, secondLo, secondHi] at l₀ u₀ l₁ u₁ l₂ u₂
  have hr₀ : 0 < r₀ := by linarith
  have hr₁ : 1 + κ < r₁ := by linarith [kappa_bounds.2]
  have hr₂ : 1 + κ < r₂ := by linarith [kappa_bounds.2]
  have hP₁ : 0 < pitch 4 1 r₁ := by unfold pitch gap; certify_interval
  have hP₂ : 0 < pitch 4 1 r₂ := by unfold pitch gap; certify_interval
  have h₁₂ : r₁ < r₂ := by linarith
  have h₂₀ : r₂ < r₀ := by linarith
  let H : Fin 5 → (Fin 5 → ℝ) := ![symmetricShape 4 1 r₀,
    asymmetricShape 7 1 r₁ false, asymmetricShape 7 1 r₁ true,
    asymmetricShape 7 1 r₂ false, asymmetricShape 7 1 r₂ true]
  let roots : Fin 5 → ℝ := ![r₀, r₁, r₁, r₂, r₂]
  let ratio (h : Fin 5 → ℝ) := (h 1 + h 4) / (h 2 + h 3)
  have hratio (i : Fin 5) : ratio (H i) = roots i := by
    fin_cases i
    · exact symmetricShape_ratio hr₀
    · exact asymmetricShape_ratio hr₁ false
    · exact asymmetricShape_ratio hr₁ true
    · exact asymmetricShape_ratio hr₂ false
    · exact asymmetricShape_ratio hr₂ true
  have hn₁ := asymmetricShape_ne hr₁ hp₁ hP₁
  have hn₂ := asymmetricShape_ne hr₂ hp₂ hP₂
  have hH : Function.Injective H := by
    intro i j he
    have hh : roots i = roots j := (hratio i).symm.trans ((congrArg ratio he).trans (hratio j))
    fin_cases i <;> fin_cases j <;> (try rfl) <;>
      norm_num [roots] at hh <;>
      (first | linarith only [hh, h₁₂, h₂₀] |
        exact (hn₁ he).elim | exact (hn₁ he.symm).elim |
        exact (hn₂ he).elim | exact (hn₂ he.symm).elim)
  have hs : ∀ i, IsReg5Solution (reg5Reflection 7 4 1) (H i) := by
    intro i
    fin_cases i
    · exact symmetricShape_solution (by norm_num) (by norm_num) one_pos hr₀ hp₀
    · exact asymmetricShape_solution (by norm_num) (by norm_num) one_pos hr₁ hp₁ hP₁ false
    · exact asymmetricShape_solution (by norm_num) (by norm_num) one_pos hr₁ hp₁ hP₁ true
    · exact asymmetricShape_solution (by norm_num) (by norm_num) one_pos hr₂ hp₂ hP₂ false
    · exact asymmetricShape_solution (by norm_num) (by norm_num) one_pos hr₂ hp₂ hP₂ true
  refine ⟨two_cos_two_pi_div_five, sin_two_pi_div_five, H, hH, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨S, hS, eqS⟩ := regular_pentagon_reflection_card_le_five 7 4 1 (by norm_num) one_pos
    have hsub : Finset.univ.image H ⊆ S := by
      intro h hh
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh
      exact (eqS _).mp (hs i)
    have hcard : (Finset.univ.image H).card = 5 := by
      rw [Finset.card_image_of_injective _ hH]
      simp
    have hEq : Finset.univ.image H = S := by
      apply Finset.eq_of_subset_of_card_le hsub
      omega
    intro h
    rw [eqS, ← hEq]
    simp only [Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  · intro k
    exact ⟨reg5Vertex_mem_supportPolygon (hs k).1, edgeLength_reg5_eq_vertex_distance (hs k).1,
      coneVolumeJac_reg5_eq_fderiv (H k)⟩
  · intro i
    fin_cases i
    · exact symmetric_det_pos h₀
    · have h := asymmetric_det_sign (Or.inl h₁) false
      rwa [ite_eq_left (show r₁ < 4 by linarith)] at h
    · have h := asymmetric_det_sign (Or.inl h₁) true
      rwa [ite_eq_left (show r₁ < 4 by linarith)] at h
  · have h := asymmetric_det_sign (Or.inr h₂) false
    rwa [ite_eq_right (show ¬ r₂ < 4 by linarith)] at h
  · have h := asymmetric_det_sign (Or.inr h₂) true
    rwa [ite_eq_right (show ¬ r₂ < 4 by linarith)] at h


open Filter in
private theorem quartic_neg_after {a b c x y u : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx : 1 + κ < x) (hxy : x < y) (hyu : y < u)
    (hQx : quartic a b c x = 0) (hQy : quartic a b c y = 0) :
    quartic a b c u < 0 := by
  let p := shiftedQuartic a b c
  have hn : p.natDegree = 4 :=
    polynomial4_degree (mul_ne_zero (neg_ne_zero.mpr kappa_pos.ne') hc.ne')
  have hd : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hlead : p.leadingCoeff = -κ * c := by
    unfold Polynomial.leadingCoeff
    rw [hn]
    simp only [p, shiftedQuartic, polynomial4, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hlim := p.tendsto_atBot_of_leadingCoeff_nonpos hd
    (hlead ▸ (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr kappa_pos.le) hc.le))
  have hneg : ∀ᶠ w in atTop, p.eval w < 0 := hlim.eventually (eventually_lt_atBot 0)
  obtain ⟨w, hw, hwneg⟩ := ((eventually_gt_atTop (u - (1 + κ))).and hneg).exists
  have hvneg : quartic a b c (w + 1 + κ) < 0 :=
    (shiftedQuartic_eval a b c w) ▸ hwneg
  by_contra! hu
  have hcont : Continuous (fun r => -quartic a b c r) := by
    unfold quartic gap numerator turning
    fun_prop
  obtain ⟨z, hz, hQz⟩ := exists_root_between hcont (show u ≤ w + 1 + κ by linarith)
    (neg_nonpos.mpr hu) (neg_nonneg.mpr hvneg.le)
  have hyz : y < z := hyu.trans_le hz.1
  exact quartic_no_three ha hc hx (hx.trans hxy) (hx.trans (hxy.trans hyz))
    hxy.ne (hxy.trans hyz).ne hyz.ne hQx hQy (neg_eq_zero.mp hQz)

private theorem pitch_cutoff {a b c x y R K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 1 + κ < x) (hxy : x < y)
    (hQx : quartic a b c x = 0) (hQy : quartic a b c y = 0) (hpy : 0 < pitch b c y)
    (hR : 4 * κ < R) (hpR : 0 < pitch b c R)
    (bound : ∀ u, R ≤ u → K * gap u ^ 2 < areaFactor u) :
    K * c < a := by
  let v := R + b / (κ * c) + 1
  have hk := mul_pos kappa_pos hc
  have hRpos : 0 < R := by linarith [kappa_pos]
  have hv : R < v := by dsimp [v]; linarith [div_pos hb hk]
  have hvpos : 0 < v := hRpos.trans hv
  have hv' : b < κ * c * v := by
    dsimp [v]
    have he := mul_div_cancel₀ b hk.ne'
    nlinarith only [he, mul_pos hk (show 0 < R + 1 by linarith)]
  have hnv : pitch b c v < 0 := by
    unfold pitch gap
    nlinarith only [mul_pos (sub_pos.mpr hv') hvpos, mul_pos hb kappa_pos]
  have hcont : Continuous (fun r => -pitch b c r) := by unfold pitch gap; fun_prop
  obtain ⟨u, hu, hr⟩ := exists_root_between hcont hv.le
    (neg_nonpos.mpr hpR.le) (neg_nonneg.mpr hnv.le)
  have hpu : pitch b c u = 0 := neg_eq_zero.mp hr
  have hu₄ : 4 * κ < u := hR.trans_le hu.1
  have hu₁ : 1 + κ < u := by linarith [kappa_bounds.1]
  have hM := gap_pos hu₁
  have hbu : b < 2 * κ * c * u := by
    apply (lt_of_mul_lt_mul_right _ hM.le)
    have hup : 0 < u := by linarith [kappa_pos]
    unfold pitch at hpu
    rw [sub_eq_zero.mp hpu, show gap u = u - 2 * κ from rfl]
    nlinarith only [mul_pos (mul_pos hk hup) (sub_pos.mpr hu₄)]
  have hyu : y < u := by
    by_contra! hyu
    have hyb : b - κ * c * (y + u) < 0 := by
      nlinarith only [hbu, mul_nonneg hk.le (sub_nonneg.mpr hyu)]
    have h : pitch b c y - pitch b c u = (y - u) * (b - κ * c * (y + u)) := by
      unfold pitch gap
      ring
    linarith only [h, hpy, hpu, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyu) hyb.le]
  have hQ := quartic_neg_after ha hc hx hxy hyu hQx hQy
  have heq : quartic a b c u * gap u =
      (c * areaFactor u - a * gap u ^ 2) * (u - κ) := by
    unfold quartic areaFactor
    have hp := hpu
    unfold pitch at hp
    linear_combination (norm := (unfold gap; ring)) numerator u * hp
  have hn : c * areaFactor u - a * gap u ^ 2 < 0 := by
    apply neg_of_mul_neg_left _ (show 0 ≤ u - κ by linarith)
    rw [← heq]
    exact mul_neg_of_neg_of_pos hQ hM
  by_contra! h
  have hc' := mul_pos hc (sub_pos.mpr (bound u hu.1))
  have ha' := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (gap u))
  nlinarith only [hn, hc', ha']

private theorem cutoff_growth {R K u : ℝ} (hRu : R ≤ u)
    (h₀ : K * gap R ^ 2 < areaFactor R)
    (h₁ : 0 ≤ 4 * κ ^ 2 * (3 * R ^ 2 - 2 * (1 + 3 * κ) * R + 3) - 2 * K * gap R)
    (h₂ : 0 ≤ 4 * κ ^ 2 * (3 * R - (1 + 3 * κ)) - K) :
    K * gap u ^ 2 < areaFactor u := by
  have he :
      (areaFactor u - K * gap u ^ 2) - (areaFactor R - K * gap R ^ 2) =
      (4 * κ ^ 2 * (3 * R ^ 2 - 2 * (1 + 3 * κ) * R + 3) - 2 * K * gap R) * (u - R) +
      (4 * κ ^ 2 * (3 * R - (1 + 3 * κ)) - K) * (u - R) ^ 2 +
      4 * κ ^ 2 * (u - R) ^ 3 := by
    unfold areaFactor numerator turning gap
    golden_ring
  have hg := sub_nonneg.mpr hRu
  linarith only [he, h₀, mul_nonneg h₁ hg, mul_nonneg h₂ (sq_nonneg (u - R)),
    show 0 ≤ 4 * κ ^ 2 * (u - R) ^ 3 by positivity]

private theorem cutoff_35 {u : ℝ} (hu : 3.75 ≤ u) :
    3.5 * gap u ^ 2 < areaFactor u := by
  apply cutoff_growth hu
  · unfold gap areaFactor numerator turning; certify_interval
  · unfold gap; certify_interval
  · certify_interval

private theorem cutoff_6 {u : ℝ} (hu : 4.8 ≤ u) :
    6 * gap u ^ 2 < areaFactor u := by
  apply cutoff_growth hu
  · unfold gap areaFactor numerator turning; certify_interval
  · unfold gap; certify_interval
  · certify_interval

private theorem cutoff_7 {u : ℝ} (hu : 5 ≤ u) :
    7 * gap u ^ 2 < areaFactor u := by
  apply cutoff_growth hu
  · unfold gap areaFactor numerator turning; certify_interval
  · unfold gap; certify_interval
  · certify_interval

private theorem two_asymmetric_of_five {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {H : Fin 5 → (Fin 5 → ℝ)} (hi : Function.Injective H)
    (hv : ∀ i, IsReg5Solution (reg5Reflection a b c) (H i)) :
    ∃ x y, x < y ∧ x ∈ asymmetricRoots a b c ∧ y ∈ asymmetricRoots a b c := by
  classical
  have hcard : (Finset.univ.image H).card = 5 := by
    rw [Finset.card_image_of_injective _ hi]
    simp
  have hsub : Finset.univ.image H ⊆ candidateSupports a b c := by
    intro h hh
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh
    exact solution_mem_candidates ha hc (hv i)
  have hl := (Finset.card_mono hsub).trans candidateSupports_card
  rw [hcard] at hl
  have hne : (asymmetricRoots a b c).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty] at hl
    have hs := symmetricRoots_card (a := a) (b := b) hc
    omega
  have hs := symmetricRoots_card_of_asymmetric hc hne
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
    (show 1 < (asymmetricRoots a b c).card by omega)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h, hx, hy⟩
  · exact ⟨y, x, h, hy, hx⟩

/-- The five-solution integer target `(7,4,1,1,4)` uniquely minimizes total area and
the largest coordinate among positive reflection-symmetric integer targets. -/
theorem regular_pentagon_74114_minimal_integer :
    (∃ H : Fin 5 → (Fin 5 → ℝ), Function.Injective H ∧
      ∀ i, IsReg5Solution (reg5Reflection 7 4 1) (H i)) ∧
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
      (∃ H : Fin 5 → (Fin 5 → ℝ), Function.Injective H ∧
        ∀ i, IsReg5Solution (reg5Reflection a b c) (H i)) →
      (a + 2 * b + 2 * c ≤ 17 ∨ max a (max b c) ≤ 7) → a = 7 ∧ b = 4 ∧ c = 1 := by
  constructor
  · obtain ⟨-, -, H, hi, hH, -⟩ := regular_pentagon_five_nonsingular_solutions
    exact ⟨H, hi, fun i => (hH _).mpr ⟨i, rfl⟩⟩
  intro a b c ha hb hc hfive hsize
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  obtain ⟨H, hi, hH⟩ := hfive
  obtain ⟨x, y, hxy, hx, hy⟩ := two_asymmetric_of_five ha' hc' hi hH
  obtain ⟨hx, hQx, -⟩ := (mem_asymmetricRoots hc').1 hx
  obtain ⟨hy, hQy, hpy⟩ := (mem_asymmetricRoots hc').1 hy
  have hlarge : 3 * c < b := by exact_mod_cast asymmetric_b_large hc' hy hpy
  have apply_cutoff (R K B : ℝ) (hR : 4 * κ < R) (hP : 0 < pitch B 1 R)
      (hB : B * c ≤ b) (hbound : ∀ u, R ≤ u → K * gap u ^ 2 < areaFactor u) :
      K * c < a := by
    apply pitch_cutoff ha' hb' hc' hx hxy hQx hQy hpy hR _ hbound
    have hM := gap_pos (r := R) (by linarith [kappa_bounds.1])
    unfold pitch at hP ⊢
    nlinarith only [mul_pos hc' hP, mul_nonneg (sub_nonneg.mpr hB) hM.le]
  simp only [max_le_iff] at hsize
  have hac : a ≤ 7 := by omega
  have hc1 : c = 1 := by
    by_contra hc1
    have hb7 : b = 7 := by omega
    have hc2 : c = 2 := by omega
    have hcut := apply_cutoff 3.75 3.5 3.5
      (by certify_interval) (by unfold pitch gap; certify_interval)
      (by norm_num [hb7, hc2]) (fun _ => cutoff_35)
    have hac' : (a : ℝ) ≤ 7 := by exact_mod_cast hac
    norm_num [hc2] at hcut
    linarith
  have hb4 : b = 4 := by
    by_contra hb4
    have hb5 : 5 ≤ b := by omega
    have hcut := apply_cutoff 5 7 5
      (by certify_interval) (by unfold pitch gap; certify_interval)
      (by norm_num [hc1]; exact_mod_cast hb5) (fun _ => cutoff_7)
    have hac' : (a : ℝ) ≤ 7 := by exact_mod_cast hac
    norm_num [hc1] at hcut
    linarith
  refine ⟨?_, hb4, hc1⟩
  by_contra ha7
  have ha6 : a ≤ 6 := by omega
  have hcut := apply_cutoff 4.8 6 4
    (by certify_interval) (by unfold pitch gap; certify_interval)
    (by norm_num [hb4, hc1]) (fun _ => cutoff_6)
  have ha6' : (a : ℝ) ≤ 6 := by exact_mod_cast ha6
  norm_num [hc1] at hcut
  linarith

/-- Every edge has length `2 * (h 0 + h 1 + h 2) / √3` for regular triangle normals. -/
def coneVolume_reg3 (h : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  h i * (h 0 + h 1 + h 2) / Real.sqrt 3

/-- Regular triangle supports have a unique solution for every positive volume vector. -/
theorem regular_triangle_coneVolume_unique (γ : Fin 3 → ℝ) (hγ : ∀ i, 0 < γ i) :
    ∃! h : Fin 3 → ℝ, (∀ i, 0 < h i) ∧ coneVolume_reg3 h = γ := by
  let G := γ 0 + γ 1 + γ 2
  have hG : 0 < G := add_pos (add_pos (hγ _) (hγ _)) (hγ _)
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  let T := Real.sqrt (Real.sqrt 3 * G)
  have hT : 0 < T := Real.sqrt_pos.2 (mul_pos hs hG)
  have hT2 : T ^ 2 = Real.sqrt 3 * G := Real.sq_sqrt (mul_pos hs hG).le
  let candidate (i : Fin 3) := Real.sqrt 3 * γ i / T
  refine ⟨candidate, ⟨fun i => div_pos (mul_pos hs (hγ i)) hT, ?_⟩, ?_⟩
  · have hsum : candidate 0 + candidate 1 + candidate 2 = T := by
      dsimp [candidate]
      field_simp
      linear_combination -hT2
    funext i
    simp only [coneVolume_reg3, hsum, candidate]
    field_simp
  · rintro h ⟨hp, he⟩
    let H := h 0 + h 1 + h 2
    have hH : 0 < H := add_pos (add_pos (hp _) (hp _)) (hp _)
    have each (i : Fin 3) : h i * H = γ i * Real.sqrt 3 :=
      (div_eq_iff hs.ne').1 (congrFun he i)
    have hH2 : H ^ 2 = Real.sqrt 3 * G := by
      dsimp [H, G]
      linear_combination each 0 + each 1 + each 2
    have hHT : H = T :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (hH2.trans hT2.symm)).resolve_right (by linarith)
    funext i
    dsimp [candidate]
    apply (eq_div_iff hT.ne').2
    rw [← hHT, each, mul_comm]

/-- Cone volumes for the counterclockwise unit normals `(1,0),(0,1),(-1,0),(0,-1)`. -/
def coneVolume_reg4 (h : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  h i * (h (i + 3) + h (i + 1)) / 2

/-- Equal opposite-pair sums characterize square-normal volume data. The supports are
parametrized by the positive sum of the second and fourth support numbers. -/
theorem regular_square_coneVolume_continuum (γ : Fin 4 → ℝ) (hγ : ∀ i, 0 < γ i) :
    let S := {h : Fin 4 → ℝ | (∀ i, 0 < h i) ∧ coneVolume_reg4 h = γ}
    let solution (w : ℝ) : Fin 4 → ℝ :=
      ![2 * γ 0 / w, γ 1 * w / (γ 0 + γ 2), 2 * γ 2 / w, γ 3 * w / (γ 0 + γ 2)]
    ((∃ h, h ∈ S) ↔ γ 0 + γ 2 = γ 1 + γ 3) ∧
      (γ 0 + γ 2 = γ 1 + γ 3 →
        S = solution '' Set.Ioi 0 ∧ Set.InjOn solution (Set.Ioi 0) ∧ S.Infinite) := by
  intro S solution
  have hs : 0 < γ 0 + γ 2 := add_pos (hγ _) (hγ _)
  have volumes (h : Fin 4 → ℝ) : coneVolume_reg4 h =
      ![h 0 * (h 1 + h 3) / 2, h 1 * (h 0 + h 2) / 2,
        h 2 * (h 1 + h 3) / 2, h 3 * (h 0 + h 2) / 2] := by
    funext i
    fin_cases i <;> simp [coneVolume_reg4, Fin.reduceAdd, add_comm]
  have oddSum (bal : γ 0 + γ 2 = γ 1 + γ 3) (w : ℝ) :
      solution w 1 + solution w 3 = w := by
    norm_num [solution]
    field_simp
    linear_combination -w * bal
  have build (bal : γ 0 + γ 2 = γ 1 + γ 3) {w : ℝ} (hw : 0 < w) :
      (∀ i, 0 < solution w i) ∧ coneVolume_reg4 (solution w) = γ := by
    constructor
    · intro i
      fin_cases i <;> simp [solution] <;>
        first | exact div_pos (mul_pos (by norm_num) (hγ _)) hw
              | exact div_pos (mul_pos (hγ _) hw) hs
    · have evenSum : solution w 0 + solution w 2 = 2 * (γ 0 + γ 2) / w := by
        norm_num [solution]
        ring
      rw [volumes]
      funext i
      fin_cases i <;> norm_num <;> simp only [oddSum bal, evenSum] <;>
        norm_num [solution] <;> field_simp
  constructor
  · constructor
    · rintro ⟨h, -, he⟩
      rw [← he]
      norm_num [coneVolume_reg4, Fin.reduceAdd, Fin.reduceSub]
      ring
    · intro bal
      exact ⟨solution 1, build bal zero_lt_one⟩
  · intro bal
    have hinj : Set.InjOn solution (Set.Ioi 0) := by
      intro x _ y _ hxy
      rw [← oddSum bal x, hxy, oddSum bal y]
    have himage : S = solution '' Set.Ioi 0 := by
      refine Set.Subset.antisymm ?_ (by rintro _ ⟨w, hw, rfl⟩; exact build bal hw)
      rintro h ⟨hp, he⟩
      let w := h 1 + h 3
      have hw : 0 < w := add_pos (hp _) (hp _)
      have evenSum : h 0 + h 2 = 2 * (γ 0 + γ 2) / w := by
        rw [← he, volumes]
        norm_num
        field_simp
        rfl
      refine ⟨w, hw, ?_⟩
      funext i
      have hi := congrFun ((volumes h).symm.trans he) i
      fin_cases i <;> norm_num [solution] at hi ⊢ <;>
        first | exact (div_eq_iff hw.ne').2 (by dsimp [w]; linarith only [hi])
              | rw [← hi, evenSum]; field_simp
    refine ⟨himage, hinj, ?_⟩
    rw [himage]
    exact (Set.Ioi_infinite 0).image hinj

end

end Minimal.Geometry
