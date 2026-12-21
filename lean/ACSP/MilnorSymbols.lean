import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Milnor K₂ of a field, with its universal pairing -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]

abbrev Words (K : Type) [Field K] := FreeAbelianGroup (Kˣ × Kˣ)

def gen (a b : Kˣ) : Words K := FreeAbelianGroup.of (a,b)

inductive Relation (K : Type) [Field K] : Words K → Prop
  | left (a b c : Kˣ) : Relation K (gen (a*b) c - (gen a c + gen b c))
  | right (a b c : Kˣ) : Relation K (gen a (b*c) - (gen a b + gen a c))
  | steinberg (a b : Kˣ) (eq : a.val + b.val = 1) : Relation K (gen a b)

def relations (K : Type) [Field K] : AddSubgroup (Words K) :=
  AddSubgroup.closure {z | Relation K z}

abbrev KTwo (K : Type) [Field K] := Words K ⧸ relations K

def symbol (a b : Kˣ) : KTwo K := QuotientAddGroup.mk' _ (gen a b)

theorem rel_zero {w : Words K} (h : Relation K w) :
    QuotientAddGroup.mk' (relations K) w = 0 :=
  (QuotientAddGroup.eq_zero_iff w).mpr (AddSubgroup.subset_closure h)

theorem symbol_left (a b c : Kˣ) : symbol (a*b) c = symbol a c + symbol b c := by
  have h := rel_zero (Relation.left a b c)
  rw [map_sub,map_add,sub_eq_zero] at h
  exact h

theorem symbol_right (a b c : Kˣ) : symbol a (b*c) = symbol a b + symbol a c := by
  have h := rel_zero (Relation.right a b c)
  rw [map_sub,map_add,sub_eq_zero] at h
  exact h

theorem steinberg {a b : Kˣ} (h : a.val + b.val = 1) : symbol a b = 0 :=
  rel_zero (Relation.steinberg a b h)

variable {A : Type} [AddCommGroup A]

def descend (p : Kˣ → Kˣ → A)
    (left : ∀ a b c, p (a*b) c = p a c + p b c)
    (right : ∀ a b c, p a (b*c) = p a b + p a c)
    (st : ∀ a b : Kˣ, a.val + b.val = 1 → p a b = 0) : KTwo K →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (fun x : Kˣ × Kˣ => p x.1 x.2)) (by
    apply (AddSubgroup.closure_le _).mpr
    intro w h
    apply AddMonoidHom.mem_ker.mpr
    cases (show Relation K w from h) with
    | left a b c => simp only [map_sub,map_add,gen,FreeAbelianGroup.lift_apply_of,left,sub_self]
    | right a b c => simp only [map_sub,map_add,gen,FreeAbelianGroup.lift_apply_of,right,sub_self]
    | steinberg a b e => simp only [gen,FreeAbelianGroup.lift_apply_of,st a b e])

theorem descend_symbol (p : Kˣ → Kˣ → A) (l r s) (a b : Kˣ) :
    descend p l r s (symbol a b) = p a b := FreeAbelianGroup.lift_apply_of _ _

theorem induction (P : KTwo K → Prop) (z : KTwo K)
    (zero : P 0) (sym : ∀ a b, P (symbol a b))
    (neg : ∀ x, P x → P (-x)) (add : ∀ x y, P x → P y → P (x+y)) : P z := by
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (relations K) z
  induction w using FreeAbelianGroup.induction_on with
  | zero => rwa [map_zero]
  | of x => exact sym x.1 x.2
  | neg x h => rw [map_neg]; exact neg _ h
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

def change (j : K →+* L) : KTwo K →+ KTwo L :=
  let f := Units.map j.toMonoidHom
  descend (fun a b => symbol (f a) (f b))
    (fun a b c => by rw [map_mul,symbol_left])
    (fun a b c => by rw [map_mul,symbol_right])
    (fun a b e => steinberg (show j a.val + j b.val = 1 by rw [← map_add,e,map_one]))

theorem change_symbol (j : K →+* L) (a b : Kˣ) : change j (symbol a b) =
    symbol (Units.map j.toMonoidHom a) (Units.map j.toMonoidHom b) :=
  by unfold change; exact descend_symbol (fun x y => symbol (Units.map j.toMonoidHom x) (Units.map j.toMonoidHom y)) _ _ _ a b

end
end ACSP.Milnor
