import ACSP.HurwitzUnitComponent

/-!
# It suffices to check cones with a longest side as base

Order the three sides by level. For the cone check both sides
through the first vertex have level at least two. In particular
there is no triangle enumeration based at a unit edge.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

def Joined (p q : V) : Prop :=
  (∃ v, Common p q v) ∧ ∀ u v, Common p q u → Common p q v → Path p q u v

theorem unit_joined {p q : V} (pq : U p q) : Joined p q := by
  obtain ⟨x,rfl,rfl⟩ := move_pair p q pq
  have a : project x • point 1 = point x := by rw [action_point,mul_one]
  have b := action_point x lifts.w
  have tr (u : V) (h : Common (point x) (point (x*lifts.w)) u) :
      Path (point x) (point (x*lifts.w)) (project x • point W) u := by
    rw [← a,← b] at h
    have h1 := h.1.act (project x)⁻¹
    have h2 := h.2.act (project x)⁻¹
    rw [inv_smul_smul] at h1 h2
    have f := (common_path ⟨h1,h2⟩).act (project x)
    rwa [a,b,smul_inv_smul] at f
  refine ⟨⟨project x • point W,?_⟩,fun u v hu hv => (tr u hu).rev.join (tr v hv)⟩
  rw [← a,← b]
  exact ⟨face_W.common.1.act _,face_W.common.2.act _⟩

def Cone (p q r : V) := ∃ v, U p v ∧ U q v ∧ U r v

theorem Cone.swap {p q r : V} (h : Cone p q r) : Cone q p r := by
  obtain ⟨v,a,b,c⟩ := h
  exact ⟨v,b,a,c⟩

theorem Cone.flip {p q r : V} (h : Cone p q r) : Cone p r q := by
  obtain ⟨v,a,b,c⟩ := h
  exact ⟨v,a,c,b⟩

def Longest : Prop :=
  ∀ p q r, E p q → E p r → E q r → ¬ U p q → ¬ U p r →
    level q r ≤ level p r → level p r ≤ level p q → Cone p q r

theorem positive_level {p q : V} (h : E p q) : 1 ≤ level p q := by
  have ne : level p q ≠ 0 := mt (level_zero _ _).mp h.1
  obtain ⟨x,rfl⟩ := point_onto p
  obtain ⟨y,rfl⟩ := point_onto q
  rw [level_point,depth] at ne ⊢
  obtain ⟨n,e⟩ := integral_norm (entry (x⁻¹*y) 2 0)
  have hn : (0:ℚ) < n := e ▸ lt_of_le_of_ne normSq_nonneg (Ne.symm ne)
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  rw [e]
  exact_mod_cast (show 1 ≤ n by omega)

theorem unit_of_shorter {p q r s : V} (h : E p q)
    (e : level p q ≤ level r s) (k : U r s) : U p q :=
  le_antisymm (e.trans_eq k) (positive_level h)

theorem base_cone (h : Longest) {p q r : V} (a : E p q) (b : E p r) (c : E q r)
    (t : ¬ (U p r ∧ U q r)) (x : level p r ≤ level p q) (y : level q r ≤ level p q) :
    Cone p q r := by
  rcases le_total (level q r) (level p r) with e | e
  · exact h p q r a b c (fun k => t ⟨unit_of_shorter b x k,unit_of_shorter c y k⟩)
      (fun k => t ⟨k,unit_of_shorter c e k⟩) e x
  have n : ¬ U q p := fun k => t ⟨unit_of_shorter b x (U_symm k),unit_of_shorter c y (U_symm k)⟩
  rw [level_symm p q] at y
  exact (h q p r (E_symm a) c b n (fun k => t ⟨unit_of_shorter b e k,k⟩) e y).swap

theorem any_cone (h : Longest) (p q r : V) (a : E p q) (b : E q r) (c : E p r)
    (ab : ¬ (U p q ∧ U q r)) (ac : ¬ (U p q ∧ U p r)) (bc : ¬ (U q r ∧ U p r)) :
    Cone p q r := by
  by_cases x : level p r ≤ level p q ∧ level q r ≤ level p q
  · exact base_cone h a c b (fun k => bc k.symm) x.1 x.2
  rcases le_total (level q r) (level p r) with y | y
  · have z : level p q ≤ level p r := le_of_not_ge (fun k => x ⟨k,y.trans k⟩)
    rw [level_symm q r] at y
    exact (base_cone h c a (E_symm b) (fun k => ab ⟨k.1,U_symm k.2⟩) z y).flip
  have z : level p q ≤ level q r := le_of_not_ge (fun k => x ⟨y.trans k,k⟩)
  rw [level_symm p q] at z
  rw [level_symm p r] at y
  exact (base_cone h b (E_symm a) (E_symm c)
    (fun k => ac ⟨U_symm k.1,U_symm k.2⟩) z y).flip.swap


end
end ACSP.Hurwitz.Arithmetic
