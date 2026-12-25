/-
Copyright (c) 2026 Wangchaohong Ke.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Scalar steps for the path and cone proofs. Graph and interval inputs are external. -/

public section

namespace Continuation

theorem path_edge {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    1 - (1 - x) - (1 - y) ≤ x * y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem outside_edge {x y z w : ℝ}
    (hz : z ≤ x) (hz' : z ≤ y) (hw : w ≤ x) :
    z * (2 * x - z) + w * (2 * y - w) ≤ 2 * x * y := by
  rcases le_total x y with h | h
  · nlinarith [sq_nonneg (x - z), mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr h)]
  · nlinarith [sq_nonneg (y - w), mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr h)]

theorem quadratic_loss {A B z : ℝ} (hA : 0 < A) :
    z * (B - A * z / 4) ≤ B ^ 2 / A := by
  apply (le_div_iff₀ hA).mpr
  nlinarith [sq_nonneg (A * z - 2 * B)]

theorem seven_layers {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {T S C : ℝ}
    (ht : T = ∑ j ∈ s, f j * g j) (hs : 0 ≤ S) (hc : 0 ≤ C)
    (h₁ : ∑ j ∈ s, f j ^ 2 ≤ 7 * S) (h₂ : ∑ j ∈ s, g j ^ 2 ≤ C * T) :
    T ≤ 7 * C * S := by
  have h : T ^ 2 ≤ (7 * S) * (C * T) := by
    calc
      _ = (∑ j ∈ s, f j * g j) ^ 2 := by rw [ht]
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq s f g
      _ ≤ _ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  by_contra! ha
  have hp : 0 < T := lt_of_le_of_lt (by positivity) ha
  nlinarith [mul_lt_mul_of_pos_right ha hp]

theorem large_path {S T C u b R l : ℝ}
    (hs : 0 ≤ S) (ht : T ≤ 7 * C * S) (hu : 0 ≤ u) (hc : 14 * u * C ≤ 59)
    (hb : b ≤ 2 * (6 / 1000) * u * T) (hr : l + (162 / 100) * S - b ≤ 2 * R) :
    l + 1266 / 1000 * S ≤ 2 * R := by
  linarith [mul_le_mul_of_nonneg_left ht hu, mul_le_mul_of_nonneg_right hc hs]

theorem sign_sizes {u p q a b : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hb : a ≤ b)
    (h : b < 1) (hp : u ≤ p * (1 + a)) (hq : u ≤ q * (1 - b)) :
    2 * u ≤ p + q := by
  have hq0 : 0 < q := pos_of_mul_pos_left (hu.trans_le hq) (by linarith)
  have hp' : u * (1 - a) ≤ p := by
    have hp0 : 0 < p := pos_of_mul_pos_left (hu.trans_le hp) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ 1 - a by linarith),
      mul_nonneg hp0.le (sq_nonneg a)]
  have hq' : u * (1 + a) ≤ q := by
    have hqa : u ≤ q * (1 - a) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hqa (show 0 ≤ 1 + a by linarith),
      mul_nonneg hq0.le (sq_nonneg a)]
  linarith

theorem secant {x u g m : ℝ} (h₁ : -m ≤ x) (h₂ : x ≤ g) :
    (u - g) * (u + m) ≤ (u - x) * (u - g + m + x) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem cone_projection {d j u M t h N q : ℝ} (hd : 0 ≤ d) (hu : 0 < u + M)
    (hw : 0 ≤ u + d)
    (hs : (t * d + h) * j * (u + M) ≤ d * ((j + M) * (N - h) + q - (u + d) * h)) :
    j * q + d * (u + d) * j * ((u + M) * t - N) / (u + d + M) +
      d * M * (q - (u + d) * N) / (u + d + M) ≤ (d + j) * (q - (u + d) * h) := by
  have hv : 0 < u + d + M := by linarith
  field_simp
  linarith [mul_le_mul_of_nonneg_left hs hw]

theorem cone_end {X Y Z L K P D B E J C H V W r m : ℝ}
    (hx : 0 ≤ X) (hz : 0 ≤ Z) (hm : 0 < m) (hr : Z ≤ r * X)
    (hc : 0 ≤ 2 - K → 0 ≤ C - (2 - K) * r - W)
    (hc' : K ≥ 2 → W ≤ C) (hw : W ≤ 0)
    (he : H * X ^ 2 + m * L ^ 2 ≤ (B - P) * E + D * L ^ 2)
    (hj : V * X ^ 2 ≤ J * Y ^ 2)
    (hbox : Y ^ 2 ≤ 4 * m * (K + H + V + W * r)) :
    0 ≤ K * X ^ 2 + (B - P) * E + D * L ^ 2 + J * Y ^ 2 - X * L * Y +
      (K - 2) * Z ^ 2 + X * Z * C + Z ^ 3 + Z * (X - L) ^ 2 := by
  have hs : 0 ≤ (K + H + V + W * r) * X ^ 2 + m * L ^ 2 - X * L * Y := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * m by positivity)
    linarith [mul_le_mul_of_nonneg_right hbox (sq_nonneg X), sq_nonneg (2 * m * L - X * Y)]
  have hq : W * r * X ^ 2 ≤ (K - 2) * Z ^ 2 + X * Z * C := by
    have h₁ := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hr hx) hw
    rcases le_total K 2 with h | h
    · have h₂ := mul_nonneg (hc (by linarith)) (mul_nonneg hx hz)
      have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hz)
        (show 0 ≤ 2 - K by linarith)
      linarith
    · linarith [mul_nonneg (sub_nonneg.mpr (hc' h)) (mul_nonneg hx hz),
        mul_nonneg (sub_nonneg.mpr h) (sq_nonneg Z)]
  linarith [pow_nonneg hz 3,
    mul_nonneg hz (sq_nonneg (X - L))]


set_option maxHeartbeats 2000000 in
-- Normalizing the full rational identity requires expansion in seven indeterminates.
theorem cone_expansion (U X Y Z L b p : ℝ) (hu : 0 < U) :
    let a := 1 / U
    let t := U - 1
    let N := U * (2 + Y)
    let d := U * X
    let j := U * Z
    let B := 1 + X
    let β := B * U
    let g := U - j
    let Q := β ^ 2 + g ^ 2 + (L * U) ^ 2
    let q := Q - b
    let K := B + a * (1 - p)
    let e := L ^ 2 + 2 * a * (X - Y - Z)
    let D := a + p * (1 - a)
    let C := 2 * a + U - 3 - Y
    (β + 1) * q - 2 * β * N + (g - 1) * b - 2 * t * β ^ 2 + p * (N ^ 2 / 2 - q) +
      (j * Q + d * j * (U * t - N) - d * U * L * (U * Y + 2 * j) - (j + d / 2) * b)
    = U ^ 3 * (K * X ^ 2 + (B - p) * e + D * L ^ 2 + a * p * Y ^ 2 / 2 - X * L * Y +
      (K - 2) * Z ^ 2 + X * Z * C + Z ^ 3 + Z * (X - L) ^ 2) -
        b * (2 + 3 * d / 2 + 2 * j - p) := by
  dsimp only
  field_simp
  ring

theorem slack_term {B p L X Y Z a : ℝ}
    (ha : 0 ≤ a) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (h : 0 ≤ L ^ 2 + 2 * a * (X - Y - Z)) :
    min (B + a * (1 - p)) (a + p * (1 - a)) * L ^ 2 -
      2 * a * max 0 (p - B) * X ≤
      (B - p) * (L ^ 2 + 2 * a * (X - Y - Z)) + (a + p * (1 - a)) * L ^ 2 := by
  have hh := mul_le_mul_of_nonneg_right
    (min_le_right (B + a * (1 - p)) (a + p * (1 - a))) (sq_nonneg L)
  rcases le_total p B with hpb | hbp
  · rw [max_eq_left (by linarith : p - B ≤ 0)]
    linarith [mul_nonneg (sub_nonneg.mpr hpb) h]
  · rw [max_eq_right (by linarith : 0 ≤ p - B)]
    have hm := mul_le_mul_of_nonneg_right
      (min_le_left (B + a * (1 - p)) (a + p * (1 - a))) (sq_nonneg L)
    linarith [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hbp)) (add_nonneg hy hz)]

theorem path_log_growth {x y : ℝ} (hx : 0 < x) (hy : x ≤ y)
    (h : 1 ≤ Real.log x) :
    Real.log (y ^ 2) / y ≤ Real.log (x ^ 2) / x := by
  have hpos : 0 < y := hx.trans_le hy
  have ha := Real.log_le_sub_one_of_pos (div_pos hpos hx)
  rw [Real.log_div hpos.ne' hx.ne'] at ha
  have hn : (Real.log y - Real.log x + 1) * x ≤ y := by
    exact (le_div_iff₀ hx).mp (by linarith)
  rw [Real.log_pow, Real.log_pow]
  norm_num
  apply (div_le_div_iff₀ hpos hx).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h)]

theorem projection_bound {U β M L t N j d b Q h : ℝ}
    (hu : 0 < U) (hb : U ≤ β) (hm : 0 ≤ M) (hm₁ : M ≤ β)
    (hm₂ : M ≤ U * L) (hd : 0 ≤ d) (hj : 0 ≤ j) (ht : 0 ≤ t)
    (hn : 2 * U ≤ N) (hi : 0 ≤ b) (hq : β * N - Q ≤ β * (N - 2 * U + 2 * j))
    (hsec : j * (Q - b) + d * β * j * ((U + M) * t - N) / (β + M) +
      d * M * (Q - b - β * N) / (β + M) ≤ (d + j) * (Q - b - β * h)) :
    j * Q + d * j * (U * t - N) - d * U * L * (N - 2 * U + 2 * j) -
      (j + d / 2) * b ≤ (d + j) * (Q - b - β * h) := by
  have hp : 0 < β + M := by linarith
  have h₁ : d * j * (U * t - N) ≤ d * β * j * ((U + M) * t - N) / (β + M) := by
    apply (le_div_iff₀ hp).mpr
    have hy : 0 ≤ N := by linarith
    linarith [mul_nonneg (mul_nonneg hd hj) (mul_nonneg hm
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hb) ht) hy))]
  have h₂ : -(d * U * L * (N - 2 * U + 2 * j)) - d * b / 2 ≤
      d * M * (Q - b - β * N) / (β + M) := by
    apply (le_div_iff₀ hp).mpr
    have hx : 0 ≤ N - 2 * U + 2 * j := by linarith
    have hb' : 0 ≤ β := by linarith
    have hul : 0 ≤ U * L := hm.trans hm₂
    have hv := mul_le_mul_of_nonneg_left hm₂ (mul_nonneg (mul_nonneg hd hb') hx)
    linarith [mul_le_mul_of_nonneg_left hq (mul_nonneg hd hm),
      mul_le_mul_of_nonneg_left hm₁ (mul_nonneg hd hi),
      mul_nonneg (mul_nonneg hd hm) (mul_nonneg hul hx)]
  linarith

set_option maxHeartbeats 2000000 in
-- Combine the expansion with both weighted sums, retaining the isolate coefficient.
theorem cone_conclusion (U X Y Z L b p h S T : ℝ)
    (hu : 0 < U) (hx : 0 ≤ X) (hb : 0 ≤ b) :
    let a := 1 / U
    let t := U - 1
    let N := U * (2 + Y)
    let d := U * X
    let j := U * Z
    let B := 1 + X
    let β := B * U
    let g := U - j
    let Q := β ^ 2 + g ^ 2 + (L * U) ^ 2
    let q := Q - b
    let K := B + a * (1 - p)
    let e := L ^ 2 + 2 * a * (X - Y - Z)
    let D := a + p * (1 - a)
    let C := 2 * a + U - 3 - Y
    (β + 1) * q - 2 * β * N + (g - 1) * b + (d + j) * (q - β * h) ≤ 2 * β ^ 2 * T →
    p * (N ^ 2 / 2 - q) + 0.74 * b * β ^ 2 / Real.sqrt N ≤
      2 * β ^ 2 * (S - Real.sqrt 2) →
    j * Q + d * j * (U * t - N) - d * U * L * (U * Y + 2 * j) - (j + d / 2) * b ≤
      (d + j) * (q - β * h) →
    2 + 3 * d / 2 + 2 * j - p ≤ 0.74 * β ^ 2 / Real.sqrt N →
    0 ≤ K * X ^ 2 + (B - p) * e + D * L ^ 2 + a * p * Y ^ 2 / 2 - X * L * Y +
      (K - 2) * Z ^ 2 + X * Z * C + Z ^ 3 + Z * (X - L) ^ 2 →
    t + Real.sqrt 2 ≤ S + T := by
  dsimp only
  intro ht hs hq hi hf
  have he := cone_expansion U X Y Z L b p hu
  dsimp only at he
  have hp : 0 < 2 * ((1 + X) * U) ^ 2 := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [show 0.74 * b * ((1 + X) * U) ^ 2 / Real.sqrt (U * (2 + Y)) =
      b * (0.74 * ((1 + X) * U) ^ 2 / Real.sqrt (U * (2 + Y))) by ring] at hs
  linarith only [ht, hs, hq, he, mul_le_mul_of_nonneg_left hi hb,
    mul_nonneg (pow_nonneg hu.le 3) hf]

theorem order_gap (n h x f z y : ℕ) (hn : 32 ≤ n) (he : n = 3 * h + f + x + z)
    (hp : f + x + z = 2 * y + x) (hf : 11 ≤ h → 7 ≤ f)
    (hg : 16 ≤ h → 9 ≤ f)
    (hs : ∀ s : ℕ, 8 ≤ h → h ≤ 15 → 32 ≤ 3 * h + s → s ≤ 9 →
      (11 ≤ h → 8 ≤ s) → n ≠ 3 * h + s) : 3 * h + 10 ≤ n := by
  by_contra hc
  exact hs (f + x + z) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)


theorem switched_edges (n m f : ℕ) (hn : 32 ≤ n) (hm : 3 ≤ m)
    (he : f + (m - 3) = 2 * (n - 1)) (hf : 24 ≤ n - 1 → 12 ≤ f) :
    m + 11 ≤ 2 * n := by
  omega

theorem excess_gap (n h f x z : ℕ) (he : n = 3 * h + f + x + z)
    (hf : 24 ≤ h → 12 ≤ f) (hh : 24 ≤ h) : 3 * h + x + z + 12 ≤ n := by
  omega

theorem low_vertex_bound (n h l x m : ℕ) (h₁ : 3 * h + 10 ≤ n) (h₂ : n = h + l)
    (h₃ : m + 11 ≤ 2 * n) (h₄ : 2 * m = 3 * l + 4 * h + x) :
    2 * n + 10 ≤ 3 * l ∧ h + x + 22 ≤ n := by
  omega

theorem cone_energy {R t ρ N : ℝ} (he : N + t ^ 2 + ρ ^ 2 ≤ 2 * ρ * R)
    (hs : 2 * Real.sqrt 2 * t + 2 ≤ N) (hr : 0 ≤ R) :
    t + Real.sqrt 2 ≤ R := by
  have h : (t + Real.sqrt 2) ^ 2 ≤ R ^ 2 := by
    nlinarith [sq_nonneg (R - ρ), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < t + Real.sqrt 2 + R by linarith)]

theorem cone_secants {ι : Type*} (s : Finset ι) (w eig : ι → ℝ)
    {u g m h N q β t d : ℝ} (hd : 0 < d)
    (hg : g < u) (hw : ∀ i ∈ s, 0 ≤ w i)
    (heig : ∀ i ∈ s, -m ≤ eig i ∧ eig i ≤ g)
    (hr : ∑ i ∈ s, w i / (u - eig i) = t + h / d)
    (hn : ∑ i ∈ s, w i = N - h) (hq : ∑ i ∈ s, w i * eig i = q - β * h) :
    (u - g) * (t * d + h) * (u + m) ≤
      d * ((u - g + m) * (N - h) + q - β * h) := by
  have ha : (u - g) * (u + m) * ∑ i ∈ s, w i / (u - eig i) ≤
      ∑ i ∈ s, ((u - g + m) * w i + w i * eig i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hlo, hhi⟩ := heig i hi
    have hpos : 0 < u - eig i := by linarith
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hpos).mpr
    linarith [mul_le_mul_of_nonneg_right (secant (u := u) hlo hhi) (hw i hi)]
  rw [hr, Finset.sum_add_distrib, ← Finset.mul_sum, hn, hq] at ha
  have he : t + h / d = (t * d + h) / d := by field_simp
  rw [he, ← mul_div_assoc, div_le_iff₀ hd] at ha
  linarith

theorem tangent_weight {x b : ℝ} (hx : 0 < x) :
    2 * b - x ≤ b ^ 2 / x := by
  apply (le_div_iff₀ hx).mpr
  nlinarith [sq_nonneg (b - x)]

theorem cone_mass_bound {N t U : ℝ} (ht : 2 * Real.sqrt 2 * t + 2 > N)
    (hu : U = t + 1) (hn : 10 ≤ N) :
    0 < U ∧ 1 / U ≤ 262 / 1000 ∧ N / U - 2 ≤ 829 / 1000 * (1 - 1 / U) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hsq := Real.sqrt_nonneg (2 : ℝ)
  have hp : 0 < t := pos_of_mul_pos_right (show 0 < 2 * Real.sqrt 2 * t by linarith)
    (by positivity)
  have hhi : Real.sqrt 2 < 2829 / 2000 := by nlinarith
  have hh := mul_lt_mul_of_pos_right hhi hp
  have hpu : 0 < U := by linarith
  refine ⟨hpu, (div_le_iff₀ hpu).mpr (by linarith), ?_⟩
  field_simp
  nlinarith

end Continuation
