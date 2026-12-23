import ACSP.HurwitzAllTriangles

/-!
# Paths in the graph of common unit neighbours

The subgroup preserving a component contains the edge stabilizer
as soon as each generating rotation fixes a vertex of that component.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

theorem U_symm {p q : V} (h : U p q) : U q p := by
  rw [U,level_symm]; exact h

theorem U_incl {p q : V} (h : U p q) : E p q := by
  unfold U at h
  constructor
  · intro e
    rw [(level_zero p q).mpr e] at h
    exact zero_ne_one h
  linarith

theorem level_action (g : Projective) (p q : V) : level (g • p) (g • q) = level p q := by
  obtain ⟨x,rfl⟩ := project_onto g
  obtain ⟨y,rfl⟩ := point_onto p
  obtain ⟨z,rfl⟩ := point_onto q
  rw [action_point,action_point,level_translate]

theorem U.act {p q : V} (h : U p q) (g : Projective) : U (g • p) (g • q) := by
  rw [U,level_action]; exact h

def Common (p q u : V) := U p u ∧ U q u

def Step (p q u v : V) := Common p q u ∧ Common p q v ∧ U u v

def Path (p q : V) := Relation.ReflTransGen (Step p q)

variable {p q u v z : V}

theorem Path.refl (u : V) : Path p q u u := Relation.ReflTransGen.refl

theorem Path.join (e : Path p q u v) (f : Path p q v z) : Path p q u z :=
  Relation.ReflTransGen.trans e f

theorem Path.rev (e : Path p q u v) : Path p q v u := by
  induction e with
  | refl => exact Path.refl _
  | tail _ a ih => exact Relation.ReflTransGen.head ⟨a.2.1,a.1,U_symm a.2.2⟩ ih

theorem Path.act (e : Path p q u v) (g : Projective) :
    Path (g • p) (g • q) (g • u) (g • v) := by
  induction e with
  | refl => exact Path.refl _
  | tail _ a ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨⟨a.1.1.act g,a.1.2.act g⟩,⟨a.2.1.1.act g,a.2.1.2.act g⟩,a.2.2.act g⟩

theorem Path.propagate (e : Path p q u v) (S : V → Prop)
    (step : ∀ a b, U p a → U q a → U p b → U q b → U a b → S a → S b) :
    S u → S v := by
  induction e with
  | refl => exact id
  | tail _ a ih => exact fun h => step _ _ a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2 (ih h)

def component (p q u : V) : Subgroup Projective where
  carrier := {g | g • p = p ∧ g • q = q ∧ Path p q u (g • u)}
  one_mem' := ⟨one_smul _ _,one_smul _ _,by rw [one_smul]; exact Path.refl _⟩
  mul_mem' := by
    rintro a b ⟨ha,ka,ea⟩ ⟨hb,kb,eb⟩
    have h := eb.act a
    rw [ha,ka,← mul_smul] at h
    exact ⟨by rw [mul_smul,hb,ha],by rw [mul_smul,kb,ka],ea.join h⟩
  inv_mem' := by
    rintro a ⟨ha,ka,ea⟩
    have h : a⁻¹ • p = p := by exact inv_smul_eq_iff.mpr ha.symm
    have k : a⁻¹ • q = q := by exact inv_smul_eq_iff.mpr ka.symm
    have f := ea.rev.act a⁻¹
    rw [h,k,inv_smul_smul] at f
    exact ⟨h,k,f⟩

theorem component_of_fixed {g : Projective} (hp : g • p = p) (hq : g • q = q)
    (e : Path p q u v) (hv : g • v = v) : g ∈ component p q u := by
  have f := e.rev.act g
  rw [hp,hq,hv] at f
  exact ⟨hp,hq,e.join f⟩


end
end ACSP.Hurwitz.Arithmetic
