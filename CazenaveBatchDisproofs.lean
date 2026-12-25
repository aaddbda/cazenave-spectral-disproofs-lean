/-
Copyright (c) 2026 Wangchaohong Ke.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Rows 10 and 36, and further bounds for Table 1 of arXiv:2611.03879v2. -/

public section

open SimpleGraph Finset
namespace Cazenave
noncomputable section

variable {n : ℕ}

/-- Count each unordered edge once, at its smaller endpoint. -/
def randic (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  ∑ i, ∑ j ∈ (G.neighborFinset i).filter (i < ·),
    1 / Real.sqrt ((G.degree i : ℝ) * G.degree j)

/-- Randić index plus the fourth root of the degree odds at a vertex. -/
def score (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℝ :=
  randic G + Real.sqrt (Real.sqrt ((G.degree v : ℝ) / ((n : ℝ) - G.degree v)))

/-- The original inequality with the usual extended graph radius converted to a natural. -/
def row36 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [Nonempty (Fin n)] : Prop :=
  (G.radius.toNat : ℝ) ≤ (univ.image (score G)).max' (univ_nonempty.image _)

private lemma path_degree (hn : 4 ≤ n) (i : Fin n) :
    (pathGraph n).degree i = if i.val = 0 ∨ i.val + 1 = n then 1 else 2 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases h : i.val = 0
  · let j : Fin n := ⟨1, by omega⟩
    have he : (pathGraph n).neighborFinset i = {j} := by
      ext x
      simp only [mem_neighborFinset, pathGraph_adj, mem_singleton, Fin.ext_iff, j]
      omega
    rw [he, card_singleton, ite_eq_left (Or.inl h)]
  by_cases t : i.val + 1 = n
  · let j : Fin n := ⟨i.val - 1, by omega⟩
    have he : (pathGraph n).neighborFinset i = {j} := by
      ext x
      simp only [mem_neighborFinset, pathGraph_adj, mem_singleton, Fin.ext_iff, j]
      omega
    rw [he, card_singleton, ite_eq_left (Or.inr t)]
  let a : Fin n := ⟨i.val - 1, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  have hab : a ≠ b := by simp only [Ne, Fin.ext_iff, a, b]; omega
  have he : (pathGraph n).neighborFinset i = {a, b} := by
    ext x
    simp only [mem_neighborFinset, pathGraph_adj, mem_insert, mem_singleton, Fin.ext_iff, a, b]
    omega
  rw [he, card_pair hab, ite_eq_right (by omega)]

private lemma weight : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  apply (div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)).mpr
  nlinarith

/-- Exact Randić index of a path, without evaluating any large finite sum. -/
theorem path_randic (hn : 4 ≤ n) :
    randic (pathGraph n) = ((n : ℝ) - 3) / 2 + Real.sqrt 2 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 2, by omega⟩
  let c : Fin n := ⟨n - 1, by omega⟩
  let bonus : ℝ := (Real.sqrt 2 - 1) / 2
  have h : ∀ i : Fin n,
      (∑ j ∈ ((pathGraph n).neighborFinset i).filter (i < ·),
        1 / Real.sqrt (((pathGraph n).degree i : ℝ) * (pathGraph n).degree j)) =
      1 / 2 - (if i = c then 1 / 2 else 0) + (if i = a then bonus else 0) +
        (if i = b then bonus else 0) := by
    intro i
    by_cases hlast : i.val + 1 = n
    · have hem : ((pathGraph n).neighborFinset i).filter (i < ·) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        have hlt := (mem_filter.mp hj).2
        omega
      rw [hem, sum_empty, ite_eq_left (show i = c by apply Fin.ext; dsimp [c]; omega),
        ite_eq_right (show i ≠ a by simp only [Ne, Fin.ext_iff, a]; omega),
        ite_eq_right (show i ≠ b by simp only [Ne, Fin.ext_iff, b]; omega)]
      ring
    let j : Fin n := ⟨i.val + 1, by omega⟩
    have hs : ((pathGraph n).neighborFinset i).filter (i < ·) = {j} := by
      ext x
      simp only [mem_filter, mem_neighborFinset, pathGraph_adj, Fin.lt_def, mem_singleton,
        Fin.ext_iff, j]
      omega
    rw [hs, sum_singleton, path_degree hn, path_degree hn]
    simp only [Fin.ext_iff, a, b, c, j]
    have hf : Real.sqrt 4 = 2 := by
      exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
    have hw : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by simpa only [one_div] using weight
    split_ifs <;> simp only [false_or] at * <;> try omega
    all_goals norm_num [hw, bonus, hf]
    all_goals ring
  unfold randic
  simp_rw [h, sum_add_distrib, sum_sub_distrib]
  simp [bonus]
  ring

private lemma walk_bound {u v : Fin n} (p : (pathGraph n).Walk u v) :
    v.val ≤ u.val + p.length := by
  induction p with
  | nil => simp
  | cons he _ ih =>
    rw [pathGraph_adj] at he
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- The endpoint distance gives the needed lower bound by twice the radius. -/
theorem path_radius_lower (hn : 4 ≤ n) (he : Even n) :
    (n : ℝ) / 2 ≤ ((pathGraph n).radius.toNat : ℝ) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let _ : Nonempty (Fin n) := ⟨a⟩
  have hc := (connected_pathGraph (n := n)).mpr (by omega)
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  have h := walk_bound p
  rw [hp] at h
  change n - 1 ≤ 0 + (pathGraph n).dist a b at h
  have hfin : (pathGraph n).radius ≠ ⊤ := radius_ne_top_iff.mpr hc
  have hle : (pathGraph n).edist a b ≤ 2 * (pathGraph n).radius :=
    edist_le_ediam.trans ediam_le_two_mul_radius
  have ht := ENat.toNat_le_toNat hle (by
    rw [← ENat.natCast_toNat hfin]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      ENat.natCast_ne_top (2 * (pathGraph n).radius.toNat))
  rw [ENat.toNat_mul, ENat.toNat_ofNat] at ht
  change (pathGraph n).dist a b ≤ 2 * (pathGraph n).radius.toNat at ht
  obtain ⟨k, hk⟩ := he
  have hm : n ≤ 2 * (pathGraph n).radius.toNat := by omega
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact_mod_cast hm

private lemma separation : Real.sqrt 2 + Real.sqrt (Real.sqrt (2 / 36928)) < 3 / 2 := by
  have ha : Real.sqrt 2 < 141421357 / 100000000 := by
    apply (Real.sqrt_lt' (by norm_num)).mpr
    norm_num
  have hb : Real.sqrt (Real.sqrt (2 / 36928)) < 8578643 / 100000000 := by
    apply (Real.sqrt_lt' (by norm_num)).mpr
    apply (Real.sqrt_lt' (by norm_num)).mpr
    norm_num
  linarith

/-- Every vertex score is strictly too small at all even orders at least 36930. -/
theorem path_score_lt (hn : 36930 ≤ n) (he : Even n) (v : Fin n) :
    score (pathGraph n) v < ((pathGraph n).radius.toNat : ℝ) := by
  have h4 : 4 ≤ n := by omega
  have hd : ((pathGraph n).degree v : ℝ) ≤ 2 := by
    rw [path_degree h4]
    split <;> norm_num
  have hn' : (36930 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : ((pathGraph n).degree v : ℝ) / ((n : ℝ) - (pathGraph n).degree v) ≤
      2 / 36928 := by
    apply div_le_div₀ (by norm_num) hd (by norm_num) (by linarith)
  unfold score
  rw [path_randic h4]
  have ht := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hq)
  linarith [separation, path_radius_lower h4 he]

/-- The connected path family refutes the actual maximum over all vertices. -/
theorem path_refutes_row36 [Nonempty (Fin n)] (hn : 36930 ≤ n) (he : Even n) :
    (pathGraph n).Connected ∧ ¬ row36 (pathGraph n) := by
  refine ⟨connected_pathGraph.mpr (by omega), ?_⟩
  unfold row36
  have hm := max'_mem (univ.image (score (pathGraph n))) (univ_nonempty.image _)
  obtain ⟨v, _, hv⟩ := mem_image.mp hm
  rw [← hv]
  exact not_le_of_gt (path_score_lt hn he v)

private lemma right_dist (u v : Fin n) (huv : u.val ≤ v.val) :
    (pathGraph n).dist u v ≤ v.val - u.val := by
  have hc := (connected_pathGraph (n := n)).mpr (by omega)
  suffices ∀ k : ℕ, ∀ w : Fin n, w.val + k = v.val → (pathGraph n).dist w v ≤ k by
    exact this _ u (by omega)
  intro k
  induction k with
  | zero =>
    intro w hw
    have he : w = v := Fin.ext (by omega)
    simp [he]
  | succ k ih =>
    intro w hw
    let x : Fin n := ⟨w.val + 1, by omega⟩
    have h1 : (pathGraph n).dist w x = 1 :=
      (pathGraph n).dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (Or.inl rfl))
    have h2 := ih x (by dsimp [x]; omega)
    have ht : (pathGraph n).dist w v ≤ (pathGraph n).dist w x + (pathGraph n).dist x v :=
      hc.dist_triangle
    omega

/-- The middle vertex realizes the matching upper bound. -/
theorem path_radius (hn : 4 ≤ n) (he : Even n) :
    ((pathGraph n).radius.toNat : ℝ) = (n : ℝ) / 2 := by
  refine le_antisymm ?_ (path_radius_lower hn he)
  obtain ⟨k, hk⟩ := he
  let c : Fin n := ⟨k, by omega⟩
  have hc := (connected_pathGraph (n := n)).mpr (by omega)
  have hb : (pathGraph n).eccent c ≤ (k : ℕ∞) := by
    rw [eccent_le_iff]
    intro v
    rw [← (hc c v).coe_dist_eq_edist]
    suffices (pathGraph n).dist c v ≤ k by exact_mod_cast this
    have hcv : c.val = k := rfl
    rcases le_total c.val v.val with h | h
    · exact (right_dist c v h).trans (by omega)
    · rw [SimpleGraph.dist_comm]
      exact (right_dist v c h).trans (by omega)
  have ht := ENat.toNat_le_toNat (radius_le_eccent.trans hb) (ENat.natCast_ne_top _)
  have ht' : (pathGraph n).radius.toNat ≤ k := by simpa using ht
  have hnat : 2 * (pathGraph n).radius.toNat ≤ n := by omega
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact_mod_cast hnat

private lemma lower_separation :
    3 / 2 < Real.sqrt 2 + Real.sqrt (Real.sqrt (2 / 36926)) := by
  have ha : 14142135 / 10000000 < Real.sqrt 2 := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num
  have hb : 857865 / 10000000 < Real.sqrt (Real.sqrt (2 / 36926)) := by
    apply (Real.lt_sqrt (by norm_num)).mpr
    apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num
  linarith

/-- Exact cutoff within the even paths of order at least four. -/
theorem even_path_iff [Nonempty (Fin n)] (hn : 4 ≤ n) (he : Even n) :
    row36 (pathGraph n) ↔ n ≤ 36928 := by
  constructor
  · intro h
    by_contra hbig
    have hbound : 36930 ≤ n := by obtain ⟨k, hk⟩ := he; omega
    exact (path_refutes_row36 hbound he).2 h
  intro hsmall
  let i : Fin n := ⟨1, by omega⟩
  have hd : (pathGraph n).degree i = 2 := by
    rw [path_degree hn, ite_eq_right (by dsimp [i]; omega)]
  unfold row36
  refine le_trans ?_ (le_max' _ (score (pathGraph n) i) (mem_image_of_mem _ (mem_univ i)))
  unfold score
  rw [path_randic hn, path_radius hn he, hd]
  have h1 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) ≤ 36928 := by exact_mod_cast hsmall
  have ht : (2 : ℝ) / 36926 ≤ 2 / ((n : ℝ) - 2) :=
    div_le_div₀ (by norm_num) le_rfl (by linarith) (by linarith)
  push_cast
  linarith [Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ht), lower_separation]

theorem counterexample_36930 :
    (pathGraph 36930).Connected ∧ ¬ row36 (pathGraph 36930) :=
  path_refutes_row36 le_rfl ⟨18465, rfl⟩

/-! Scalar implications. The graph-theoretic inputs are stated as hypotheses. -/

open Real

/-- The square-energy argument for row 1 when the second eigenvalue is at least one. -/
theorem row1_energy {ρ t m R l : ℝ} (ht : 1 ≤ t) (h : ρ ^ 2 + t ^ 2 + l ≤ 2 * m)
    (hm : m ≤ ρ * R) : l ≤ R ^ 2 - t := by
  nlinarith [sq_nonneg (R - ρ)]

private theorem log_tangent {x : ℝ} (hx : 0 < x) : log x ≤ x / (271 / 100) := by
  have h := log_le_sub_one_of_pos (div_pos hx (exp_pos 1))
  rw [log_div hx.ne' (exp_pos 1).ne', log_exp] at h
  exact le_trans (show log x ≤ x / exp 1 by linarith)
    (div_le_div_of_nonneg_left hx.le (by norm_num) (by linarith [exp_one_gt_d9]))

private theorem spectral_floor {r t : ℝ} (hr : 3 ≤ r) (ht : 2 * cos (π / r) ≤ t) :
    1 - 5 / r ^ 2 ≤ t / 2 := by
  have hp : π ^ 2 ≤ 10 := by nlinarith [pi_pos, pi_lt_d2]
  have ha := one_sub_sq_div_two_le_cos (x := π / r)
  rw [div_pow] at ha
  have h : π ^ 2 / r ^ 2 / 2 ≤ 5 / r ^ 2 := by
    have hp' : 0 < r := by linarith
    field_simp
    linarith
  linarith

/-- Row 4 after interlacing an induced path on 2r-1 vertices. -/
theorem row4_reduction {r t k : ℝ} (hr : r = 3 ∨ 4 ≤ r)
    (ht : 2 * cos (π / r) ≤ t) (hk : 2 * (r - 1) ≤ k) : r ≤ 1 + k ^ (t / 2) := by
  have h3 : 3 ≤ r := by rcases hr with h | h <;> linarith
  have ha := spectral_floor h3 ht
  have hpos : 0 ≤ t / 2 := by
    have h : 5 / r ^ 2 ≤ 1 := (div_le_one (by nlinarith)).2 (by nlinarith)
    linarith
  have hx : 0 < r - 1 := by linarith
  have hy : 0 < 2 * (r - 1) := by linarith
  suffices r - 1 ≤ (2 * (r - 1)) ^ (t / 2) by
    linarith [Real.rpow_le_rpow hy.le hk hpos]
  apply (log_le_log_iff hx (Real.rpow_pos_of_pos hy _)).mp
  rw [Real.log_rpow hy]
  have hl := log_nonneg (show 1 ≤ 2 * (r - 1) by linarith)
  rcases hr with h | h
  · subst r
    rw [cos_pi_div_three] at ht
    norm_num at *
    have hm := log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)
    norm_num at hm
    nlinarith
  have hb : 5 / r ^ 2 * log (2 * (r - 1)) ≤ log 2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by nlinarith : 0 < r ^ 2)).mpr
    have hb := log_tangent hy
    have hc : (693 : ℝ) / 1000 ≤ log 2 := by linarith [log_two_gt_d9]
    rw [div_div_eq_mul_div] at hb
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg r), sq_nonneg (r - 4)]
  have hmul := mul_le_mul_of_nonneg_right ha hl
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne'] at hb hmul ⊢
  linarith

/-- Row 20 given induced-path interlacing and a radius bound with loss at most 0.1. -/
theorem row20_reduction {r t R : ℝ} (hr : 3 ≤ r) (ht : 2 * cos (π / r) ≤ t)
    (hR : r - 1 / 10 ≤ R) : r ≤ 2 + R ^ (t / 2) := by
  have ha := spectral_floor hr ht
  have hpos : 0 ≤ t / 2 := by
    have h : 5 / r ^ 2 ≤ 1 := (div_le_one (by nlinarith)).2 (by nlinarith)
    linarith
  let x := r - 1 / 10
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hxp : 0 < x := by linarith
  have hy : 0 < r - 2 := by linarith
  have hq : 5 / r ^ 2 * log x ≤ (19 / 10) / x := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by nlinarith : 0 < r ^ 2) hxp]
    have hb := mul_le_mul_of_nonneg_right (log_tangent hxp) hxp.le
    rw [div_div_eq_mul_div] at hb
    dsimp [x] at hb ⊢
    nlinarith [sq_nonneg r]
  have hd := log_le_sub_one_of_pos (div_pos hy hxp)
  rw [log_div hy.ne' hxp.ne'] at hd
  have he : (r - 2) / x - 1 = -((19 / 10) / x) := by
    field_simp
    dsimp [x]
    ring
  rw [he] at hd
  have hz : r - 2 ≤ x ^ (t / 2) := by
    apply (log_le_log_iff hy (Real.rpow_pos_of_pos hxp _)).mp
    rw [Real.log_rpow hxp]
    linarith [mul_le_mul_of_nonneg_right ha (log_nonneg hx)]
  linarith [Real.rpow_le_rpow hxp.le hR hpos]

/-- A regular base of order N and degree x-1. Both eigenvalue bounds are required. -/
theorem cone_regular {N x t : ℝ} (hx : 1 ≤ x) (hn : x ≤ N)
    (ht : t ≤ x - 1) (hc : t ≤ N - 1 - x) :
    t + √2 ≤ N * (x - 1) / (2 * x) + √(N / x) := by
  have hp : 0 < x := by linarith
  by_cases h : 2 * x ≤ N
  · have hs := Real.sqrt_le_sqrt ((le_div_iff₀ hp).2 h)
    have hd : x - 1 ≤ N * (x - 1) / (2 * x) :=
      (le_div_iff₀ (by positivity)).2 (by nlinarith)
    linarith
  have h1 : 1 ≤ N / x := (one_le_div hp).2 hn
  have h2 : N / x ≤ 2 := (div_le_iff₀ hp).2 (by linarith)
  have h3 : 1 ≤ √(N / x) := Real.one_le_sqrt.mpr h1
  have h4 : 1 ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have h5 := Real.sqrt_le_sqrt h2
  have hs : √2 - √(N / x) ≤ 1 - N / x / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sq_sqrt (show 0 ≤ N / x by linarith),
      mul_nonneg (sub_nonneg.mpr h5) (show 0 ≤ √2 + √(N / x) - 2 by linarith)]
  rw [show N * (x - 1) / (2 * x) = N / 2 - N / x / 2 by field_simp]
  linarith

/-- Reciprocal tangent summed over any finite collection of positive weights. -/
theorem reciprocal_tangent {ι : Type*} (A : Finset ι) (w : ι → ℝ) {c : ℝ}
    (hc : 0 < c) (hw : ∀ i ∈ A, 0 < w i) :
    A.card * (2 / c) - (∑ i ∈ A, w i) / c ^ 2 ≤ ∑ i ∈ A, 1 / w i := by
  calc
    _ = ∑ i ∈ A, (2 / c - w i / c ^ 2) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_div]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have hp := hw i hi
      field_simp
      nlinarith [sq_nonneg (c - w i)]

/-- The selected arcs A come from one nonzero determinant term. B contains all other arcs.
The two mass hypotheses follow respectively from AM-GM and the Rayleigh principle. -/
theorem row15_arcs {ι : Type*} (A B : Finset ι) (w : ι → ℝ) {s : ℝ}
    (hs : 0 < s) (ha : ∀ i ∈ A, 0 < w i) (hb : ∀ i ∈ B, 0 < w i)
    (hsel : ∑ i ∈ A, w i ≤ (A.card : ℝ) + B.card)
    (hall : ∑ i ∈ A, w i + ∑ i ∈ B, w i ≤ s ^ 2 * ((A.card : ℝ) + B.card)) :
    (A.card : ℝ) ≤ ((∑ i ∈ A, 1 / w i) + ∑ i ∈ B, 1 / w i) / 2 * (1 + s) := by
  have h₁ := reciprocal_tangent A w hs ha
  have h₂ := reciprocal_tangent B w (show 0 < s * (s + 1) by positivity) hb
  let X := ∑ i ∈ A, w i
  let Y := ∑ i ∈ B, w i
  have h : 2 * (A.card : ℝ) / (1 + s) ≤
      A.card * (2 / s) - X / s ^ 2 +
      (B.card * (2 / (s * (s + 1))) - Y / (s * (s + 1)) ^ 2) := by
    change X ≤ (A.card : ℝ) + B.card at hsel
    change X + Y ≤ s ^ 2 * ((A.card : ℝ) + B.card) at hall
    have h₃ := mul_le_mul_of_nonneg_left hsel (show 0 ≤ s ^ 2 + 2 * s by positivity)
    rw [add_comm (1 : ℝ) s]
    field_simp
    linarith
  have h₄ := (div_le_iff₀ (show 0 < 1 + s by positivity)).mp (h.trans (add_le_add h₁ h₂))
  linarith

/-! Row 10. The first summand is a clique, the second contains two hubs and two leaves. -/

open Sum


abbrev FanV (m : ℕ) := Fin m ⊕ Bool ⊕ Bool

def fanAdj (A : Bool → Finset (Fin n)) : FanV n → FanV n → Prop
  | inl i, inl j => i ≠ j
  | inl i, inr (inl b) => i ∈ A b
  | inr (inl b), inl i => i ∈ A b
  | inr (inl b), inr (inr c) => b = c
  | inr (inr c), inr (inl b) => b = c
  | _, _ => False

def fanGraph (A : Bool → Finset (Fin n)) : SimpleGraph (FanV n) where
  Adj := fanAdj A
  symm := by
    constructor
    rintro (i | (b | b)) (j | (c | c)) <;> simp [fanAdj, ne_comm]
  loopless := by
    constructor
    rintro (i | (b | b)) <;> simp [fanAdj]

variable (A : Bool → Finset (Fin n))

theorem fan_connected (ha : ∀ b, (A b).Nonempty) : (fanGraph A).Connected := by
  obtain ⟨z, _⟩ := ha false
  have hcore (i : Fin n) : (fanGraph A).Reachable (inl i) (inl z) := by
    by_cases hi : i = z
    · subst i; exact Reachable.rfl
    exact Adj.reachable (show (fanGraph A).Adj (inl i) (inl z) from hi)
  have hh (b : Bool) : (fanGraph A).Reachable (inr (inl b)) (inl z) := by
    obtain ⟨i, hi⟩ := ha b
    exact (Adj.reachable (show (fanGraph A).Adj (inr (inl b)) (inl i) from hi)).trans (hcore i)
  have h (v : FanV n) : (fanGraph A).Reachable v (inl z) := by
    rcases v with i | (b | b)
    · exact hcore i
    · exact hh b
    · have had : (fanGraph A).Adj (inr (inr b)) (inr (inl b)) := rfl
      exact had.reachable.trans (hh b)
  exact ⟨fun i j => (h i).trans (h j).symm⟩

theorem fan_radius (ha : ∀ b, (A b).Nonempty) (hd : Disjoint (A false) (A true)) :
    3 ≤ (fanGraph A).radius.toNat := by
  have h : (3 : ℕ∞) ≤ (fanGraph A).radius := by
    apply le_iInf
    intro x
    obtain ⟨b, hb⟩ : ∃ b : Bool, x ≠ inr (inr b) ∧ x ≠ inr (inl b) ∧
        ¬ (fanGraph A).Adj x (inr (inl b)) := by
      rcases x with i | (b | b)
      · by_cases hi : i ∈ A false
        · exact ⟨true, by simp, by simp, disjoint_left.mp hd hi⟩
        exact ⟨false, by simp, by simp, hi⟩
      · exact ⟨!b, by simp, by simp, by simp [fanGraph, fanAdj]⟩
      · exact ⟨!b, by simp, by simp, by simp [fanGraph, fanAdj]⟩
    have hdist : 2 < (fanGraph A).edist x (inr (inr b)) := by
      refine two_lt_edist_iff.mpr ⟨hb.1, ?_, ?_⟩
      · intro he
        exact hb.2.1 (by
          rcases x with i | (c | c) <;> simp_all [fanGraph, fanAdj])
      · apply Set.eq_empty_of_forall_notMem
        intro w hw
        obtain ⟨hw₁, hw₂⟩ := ((fanGraph A).mem_commonNeighbors).mp hw
        have hwe : w = inr (inl b) := by
          rcases w with i | (c | c) <;> simp_all [fanGraph, fanAdj]
        exact hb.2.2 (hwe ▸ hw₁)
    exact le_trans (show (3 : ℕ∞) ≤ _ from Order.add_one_le_of_lt hdist) edist_le_eccent
  have he := ENat.toNat_le_toNat h (radius_ne_top_iff.mpr (fan_connected A ha))
  simpa using he

open Classical in
/-- Real degree, computed by summing the adjacency row. -/
def arcDegree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℝ :=
  ∑ u, if G.Adj v u then (1 : ℝ) else 0

open Classical in
def arcMass {V : Type} [Fintype V] (G : SimpleGraph V) (v w : V) : ℝ :=
  if G.Adj v w then 1 / √(arcDegree G v * arcDegree G w) else 0

open Classical in
/-- Rayleigh form of row 10. The ordered arc mass sums to twice the Randić index. -/
def row10 {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ f : V → ℝ, (∑ i, ∑ j, if G.Adj i j then f i * f j else 0) ≤
    ((∑ i, ∑ j, arcMass G i j) - log G.radius.toNat) * ∑ i, f i ^ 2

private lemma clique_count (i : Fin n) :
    (∑ j : Fin n, if i ≠ j then (1 : ℝ) else 0) = (n : ℝ) - 1 := by
  rw [sum_boole]
  have hh : univ.filter (fun j => i ≠ j) = univ.erase i := by
    ext j; simp [ne_comm]
  rw [hh, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    Nat.cast_sub (show 1 ≤ n by have := i.isLt; omega), Nat.cast_one]

private lemma fan_core (i : Fin n) :
    (n : ℝ) - 1 ≤ arcDegree (fanGraph A) (inl i) := by
  unfold arcDegree
  rw [Fintype.sum_sum_type]
  apply le_add_of_le_of_nonneg
  · rw [← clique_count i]
    apply sum_le_sum
    intro j _
    by_cases hij : i = j <;> simp [fanGraph, fanAdj, hij]
  exact sum_nonneg fun j _ => by split <;> norm_num

private lemma fan_hub (b : Bool) :
    arcDegree (fanGraph A) (inr (inl b)) = (A b).card + (1 : ℝ) := by
  classical
  have he : (∑ i : Fin n, if (fanGraph A).Adj (inr (inl b)) (inl i)
      then (1 : ℝ) else 0) = (A b).card := by
    calc
      _ = ∑ i : Fin n, if i ∈ A b then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ A b <;> simp [fanGraph, fanAdj, hi]
      _ = _ := by rw [sum_boole]; congr 2; ext; simp
  unfold arcDegree
  rw [Fintype.sum_sum_type, he]
  cases b <;> simp [Fintype.sum_sum_type, fanGraph, fanAdj]

private lemma fan_leaf (b : Bool) :
    arcDegree (fanGraph A) (inr (inr b)) = 1 := by
  cases b <;> simp [arcDegree, Fintype.sum_sum_type, fanGraph, fanAdj]

private lemma fan_clique_mass (hn : (n : ℝ) = 100000000) :
    (∑ i : Fin n, ∑ j : Fin n, arcMass (fanGraph A) (inl i) (inl j)) ≤ n := by
  let w := (n : ℝ) - 1
  have hw : 0 < w := by unfold w; linarith
  suffices ∀ i : Fin n, (∑ j : Fin n, arcMass (fanGraph A) (inl i) (inl j)) ≤ 1 by
    simpa using sum_le_sum (s := univ) (fun i _ => this i)
  intro i
  calc
    _ ≤ ∑ j : Fin n, (if i ≠ j then (1 : ℝ) else 0) / w := by
      apply sum_le_sum
      intro j _
      unfold arcMass
      split
      next h =>
        rw [ite_eq_left (show i ≠ j from h)]
        have h₁ : w ≤ arcDegree (fanGraph A) (inl i) := fan_core A i
        have h₂ : w ≤ arcDegree (fanGraph A) (inl j) := fan_core A j
        apply one_div_le_one_div_of_le hw
        simpa [Real.sqrt_mul_self hw.le] using Real.sqrt_le_sqrt
          (mul_le_mul h₁ h₂ hw.le (hw.le.trans h₁))
      next h =>
        rw [ite_eq_right (show ¬ i ≠ j from h)]
        simp
    _ = 1 := by rw [← sum_div, clique_count]; exact div_self hw.ne'

private lemma fan_spokes (hn : (n : ℝ) = 100000000)
    (ha : ∀ b, (A b).card = 10000) (b : Bool) :
    (∑ i : Fin n, arcMass (fanGraph A) (inr (inl b)) (inl i)) ≤ 1 / 100 := by
  calc
    _ ≤ ∑ i : Fin n, if i ∈ A b then (1 : ℝ) / 1000000 else 0 := by
      apply sum_le_sum
      intro i _
      unfold arcMass
      split
      next h =>
        rw [ite_eq_left (show i ∈ A b from h), fan_hub, ha]
        apply one_div_le_one_div_of_le (by norm_num)
        apply Real.le_sqrt_of_sq_le
        have hi := fan_core A i
        push_cast
        linarith
      next h => rw [ite_eq_right (show i ∉ A b from h)]
    _ = 1 / 100 := by
      rw [← sum_filter, show univ.filter (fun i => i ∈ A b) = A b by ext; simp,
        sum_const, nsmul_eq_mul, ha]
      norm_num

private lemma fan_end (ha : ∀ b, (A b).card = 10000) (b : Bool) :
    arcMass (fanGraph A) (inr (inl b)) (inr (inr b)) ≤ 1 / 100 := by
  unfold arcMass
  rw [ite_eq_left (show (fanGraph A).Adj (inr (inl b)) (inr (inr b)) from rfl),
    fan_hub, fan_leaf, ha]
  apply one_div_le_one_div_of_le (by norm_num)
  apply Real.le_sqrt_of_sq_le
  norm_num

private lemma arc_comm {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V) :
    arcMass G x y = arcMass G y x := by
  unfold arcMass
  split
  next h => rw [ite_eq_left h.symm, mul_comm]
  next h => rw [ite_eq_right (fun h' => h h'.symm)]

private lemma arc_zero {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V)
    (h : ¬ G.Adj x y) : arcMass G x y = 0 := by
  exact ite_eq_right h

theorem fan_mass (hn : (n : ℝ) = 100000000) (ha : ∀ b, (A b).card = 10000) :
    (∑ x, ∑ y, arcMass (fanGraph A) x y) ≤ (n : ℝ) + 8 / 100 := by
  let G := fanGraph A
  let hub (b : Bool) : FanV n := inr (inl b)
  let leaf (b : Bool) : FanV n := inr (inr b)
  have h1 (i : Fin n) (b : Bool) : arcMass G (inl i) (leaf b) = 0 :=
    arc_zero _ _ _ (by simp [G, leaf, fanGraph, fanAdj])
  have h2 (i : Fin n) (b : Bool) : arcMass G (leaf b) (inl i) = 0 :=
    (arc_comm _ _ _).trans (h1 i b)
  have h3 (b c : Bool) : arcMass G (hub b) (hub c) = 0 :=
    arc_zero _ _ _ (by simp [G, hub, fanGraph, fanAdj])
  have h4 (b c : Bool) : arcMass G (leaf b) (leaf c) = 0 :=
    arc_zero _ _ _ (by simp [G, leaf, fanGraph, fanAdj])
  have h5 (b : Bool) : arcMass G (hub b) (leaf (!b)) = 0 :=
    arc_zero _ _ _ (by simp [G, hub, leaf, fanGraph, fanAdj])
  have h6 (b c : Bool) : arcMass G (leaf b) (hub c) = arcMass G (hub c) (leaf b) :=
    arc_comm _ _ _
  have h7 (i : Fin n) (b : Bool) : arcMass G (inl i) (hub b) = arcMass G (hub b) (inl i) :=
    arc_comm _ _ _
  have ht : arcMass G (hub true) (leaf false) = 0 := h5 true
  have hf : arcMass G (hub false) (leaf true) = 0 := h5 false
  simp only [G, hub, leaf] at h1 h2 h3 h4 h6 h7 ht hf
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, h1, h2, h3, h4, h6, h7, ht, hf,
    sum_const_zero, add_zero, zero_add, sum_add_distrib]
  linarith [fan_clique_mass A hn, fan_spokes A hn ha true, fan_spokes A hn ha false,
    fan_end A ha true, fan_end A ha false]

/-- The Rayleigh test vector is one on the clique and zero on the four extra vertices. -/
def coreVector : FanV n → ℝ
  | inl _ => 1
  | inr _ => 0

theorem fan_refutes (hn : (n : ℝ) = 100000000) (ha : ∀ b, (A b).card = 10000)
    (hd : Disjoint (A false) (A true)) :
    (fanGraph A).Connected ∧ ¬ row10 (fanGraph A) := by
  have hne (b : Bool) : (A b).Nonempty := card_pos.mp (by rw [ha]; norm_num)
  refine ⟨fan_connected A hne, fun h => ?_⟩
  have hr : (3 : ℝ) ≤ (fanGraph A).radius.toNat := by
    exact_mod_cast fan_radius A hne hd
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hr
  have hm := fan_mass A hn ha
  specialize h coreVector
  have hnorm : ∑ i : FanV n, coreVector i ^ 2 = (n : ℝ) := by
    simp [Fintype.sum_sum_type, coreVector]
  classical
  have hsum (i : Fin n) :
      (∑ j : Fin n, if (fanGraph A).Adj (inl i) (inl j) then
        (1 : ℝ) * 1 else 0) = (n : ℝ) - 1 := by
    rw [← clique_count i]
    apply sum_congr rfl
    intro j _
    by_cases hij : i = j <;> simp [fanGraph, fanAdj, hij]
  rw [hnorm] at h
  conv_lhs at h =>
    simp only [Fintype.sum_sum_type, hsum, coreVector, zero_mul, mul_zero, ite_self,
      sum_const_zero, zero_add, add_zero, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  rw [hn] at h hm
  linarith [log_three_gt_d9]

/-- Two disjoint consecutive blocks in the core of order one hundred million. -/
def fanBlock (b : Bool) : Fin 10000 ↪ Fin 100000000 where
  toFun i := ⟨i.val + (if b then 10000 else 0), by split <;> omega⟩
  inj' := by
    intro i j hij
    simp only [Fin.ext_iff] at hij
    exact Fin.ext (Nat.add_right_cancel hij)

def fanSets (b : Bool) := univ.map (fanBlock b)

theorem counterexample_100000004 :
    (fanGraph fanSets).Connected ∧ ¬ row10 (fanGraph fanSets) := by
  apply fan_refutes fanSets (by norm_num)
  · intro b
    rw [fanSets, card_map, card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, _, hi⟩ := mem_map.mp hx
    obtain ⟨j, _, hj⟩ := mem_map.mp hy
    have h := congrArg Fin.val (hi.trans hj.symm)
    simp [fanBlock] at h
    omega

end
end Cazenave
end
