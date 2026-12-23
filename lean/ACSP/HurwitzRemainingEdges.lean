import ACSP.HurwitzLongestEdge

/-!
# Reduction to representatives at levels two, three and four

For a set of representatives only the graph of common unit
neighbours and the triangles in decreasing order of side level
need checking. The unit case is proved without enumeration.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

open ACSP.Hurwitz.Complex
open ACSP.Hurwitz.Words.Thirteen
open ACSP.Hurwitz.Words (H A B)

theorem E.act {p q : V} (h : E p q) (g : Projective) : E (g • p) (g • q) := by
  exact ⟨fun e => h.1 (MulAction.injective g e),by rw [level_action]; exact h.2⟩

theorem Common.act {p q u : V} (h : Common p q u) (g : Projective) :
    Common (g • p) (g • q) (g • u) := ⟨h.1.act g,h.2.act g⟩

theorem Joined.act {p q : V} (h : Joined p q) (g : Projective) : Joined (g • p) (g • q) := by
  obtain ⟨⟨u,hu⟩,k⟩ := h
  refine ⟨⟨_,hu.act g⟩,?_⟩
  intro x y hx hy
  have a := hx.act g⁻¹
  have b := hy.act g⁻¹
  rw [inv_smul_smul,inv_smul_smul] at a b
  have e := (k _ _ a b).act g
  rwa [smul_inv_smul,smul_inv_smul] at e

theorem Cone.act {p q r : V} (h : Cone p q r) (g : Projective) :
    Cone (g • p) (g • q) (g • r) := by
  obtain ⟨u,a,b,c⟩ := h
  exact ⟨_,a.act g,b.act g,c.act g⟩

def EdgeCheck (p q : V) : Prop :=
  Joined p q ∧ ∀ r, E p r → E q r → ¬ U p r →
    level q r ≤ level p r → level p r ≤ level p q → Cone p q r

theorem EdgeCheck.act {p q : V} (h : EdgeCheck p q) (g : Projective) :
    EdgeCheck (g • p) (g • q) := by
  refine ⟨h.1.act g,?_⟩
  intro r a b c e f
  have d := a.act g⁻¹
  have k := b.act g⁻¹
  rw [inv_smul_smul] at d k
  have s (x : V) : level x (g⁻¹ • r) = level (g • x) r := by
    rw [← level_action g x,smul_inv_smul]
  have t : ¬ U p (g⁻¹ • r) := by rw [U,s]; exact c
  rw [level_action] at f
  have z := (h.2 _ d k t (by rw [s,s]; exact e) (by rw [s]; exact f)).act g
  rwa [smul_inv_smul] at z

def NonunitChecks : Prop := ∀ p q, E p q → ¬ U p q → EdgeCheck p q

theorem neighbours_of_checks (h : NonunitChecks) : Neighbours E U := by
  have joined (p q : V) (a : E p q) : Joined p q := by
    by_cases b : U p q
    · exact unit_joined b
    exact (h p q a b).1
  refine ⟨U_symm,U_incl,fun p q a => (joined p q a).1,?_,any_cone ?_⟩
  · intro p q a S step u v pu qu pv qv
    exact ((joined p q a).2 u v ⟨pu,qu⟩ ⟨pv,qv⟩).propagate S step
  intro p q r a b c d
  exact (h p q a d).2 r b c

def Spans (R : Set V) : Prop :=
  ∀ q, E (point 1) q → ¬ U (point 1) q →
    ∃ v ∈ R, ∃ g : Projective, g • point 1 = point 1 ∧ g • v = q

theorem from_representatives {R : Set V} (s : Spans R)
    (checks : ∀ v ∈ R, EdgeCheck (point 1) v) : NonunitChecks := by
  intro p q a b
  obtain ⟨x,rfl⟩ := point_onto p
  have f : (project x)⁻¹ • point x = point 1 := by
    rw [← map_inv,action_point,inv_mul_cancel]
  have d := a.act (project x)⁻¹
  rw [f] at d
  have n : ¬ U (point 1) ((project x)⁻¹ • q) := by
    intro h
    have z := h.act (project x)
    rw [smul_inv_smul,action_point,mul_one] at z
    exact b z
  obtain ⟨v,hv,g,hg,eg⟩ := s _ d n
  have t := (checks v hv).act g
  rw [hg,eg] at t
  have result := t.act (project x)
  rwa [smul_inv_smul,action_point,mul_one] at result

theorem presentation_of_checks {R : Set V} (s : Spans R)
    (checks : ∀ v ∈ R, EdgeCheck (point 1) v)
    (connected : Connected E) (cover : Trivializes E Long) :
    ∃ e : H ≃* Projective, e A = generators.a ∧ e B = generators.b :=
  from_level_four (neighbours_of_checks (from_representatives s checks)) connected cover


end
end ACSP.Hurwitz.Arithmetic
