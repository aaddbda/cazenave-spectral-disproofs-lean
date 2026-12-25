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
import Mathlib.Tactic

/-! Even paths refute row 36 of Table 1 of arXiv:2611.03879v2. -/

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

end
end Cazenave
end
