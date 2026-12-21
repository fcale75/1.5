import ACSP.SymplecticPair

/-!
# The subgroup preserving the projection onto the last pair

Symplecticity forces the off-diagonal block to vanish. Pairing with
the image of the first summand detects each of its coordinates.
-/
namespace ACSP.Sp
open Matrix Hermitian.RowModel
open scoped Matrix
noncomputable section
variable {n : ℕ} {P : Type*} [Field P]

def withPair (g : GroupSp (Fin n) P) : Vec (Fin (n+1)) P →ₗ[P] Vec (Fin (n+1)) P :=
  (separate n P).symm.toLinearMap.comp
    (((Matrix.toLin' g.val).prodMap LinearMap.id).comp (separate n P).toLinearMap)

theorem withPair_apply (g : GroupSp (Fin n) P) (x : Vec (Fin (n+1)) P) :
    withPair g x = appendPair (act g (prefixVec x)) (pairAt (Fin.last n) x) := rfl

theorem withPair_form (g : GroupSp (Fin n) P) (x y : Vec (Fin (n+1)) P) :
    form (withPair g x) (withPair g y) = form x y := by
  rw [form_prefix,form_prefix x y,withPair_apply,withPair_apply,
    prefix_append,prefix_append,pair_append,pair_append,preserved]

def extendPair (n : ℕ) (P : Type*) [Field P] :
    GroupSp (Fin n) P →* GroupSp (Fin (n+1)) P where
  toFun g := ⟨_,symplectic_of_preserves _ (withPair_form g)⟩
  map_one' := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    change (LinearMap.toMatrix' (withPair 1)) *ᵥ _ = (1 : Matrix _ _ P) *ᵥ _
    rw [LinearMap.toMatrix'_mulVec,one_mulVec,withPair_apply,act_one,append_prefix]
  map_mul' g h := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    change LinearMap.toMatrix' (withPair (g*h)) *ᵥ _ =
      (LinearMap.toMatrix' (withPair g) * LinearMap.toMatrix' (withPair h)) *ᵥ _
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec,withPair_apply,withPair_apply,withPair_apply,
      prefix_append,pair_append,act_mul]

theorem extendPair_act (g : GroupSp (Fin n) P) (x : Vec (Fin (n+1)) P) :
    act (extendPair n P g) x = appendPair (act g (prefixVec x)) (pairAt (Fin.last n) x) :=
  LinearMap.toMatrix'_mulVec (withPair g) x

def smallBlock (g : GroupSp (Fin (n+1)) P) : Vec (Fin n) P →ₗ[P] Vec (Fin n) P :=
  ((LinearMap.fst P _ _).comp (separate n P).toLinearMap).comp
    ((Matrix.toLin' g.val).comp ((separate n P).symm.toLinearMap.comp (LinearMap.inl P _ _)))

theorem smallBlock_apply (g : GroupSp (Fin (n+1)) P) (x : Vec (Fin n) P) :
    smallBlock g x = prefixVec (act g (appendPair x 0)) := rfl

theorem extendPair_range (g : GroupSp (Fin (n+1)) P) :
    g ∈ (extendPair n P).range ↔ ∀ x, pairAt (Fin.last n) (act g x) = pairAt (Fin.last n) x := by
  constructor
  · rintro ⟨h,rfl⟩ x
    rw [extendPair_act,pair_append]
  intro fix
  have e (x : Vec (Fin n) P) (y : Vec (Fin (n+1)) P) :
      form (smallBlock g x) (prefixVec (act g y)) = form x (prefixVec y) := by
    have t := preserved g (appendPair x 0) y
    rw [form_prefix,form_prefix (appendPair x 0) y,fix,fix,pair_append,prefix_append] at t
    simpa only [add_left_inj,sub_left_inj,smallBlock_apply] using t
  have sm (x y : Vec (Fin n) P) : form (smallBlock g x) (smallBlock g y) = form x y := by
    simpa only [smallBlock_apply,prefix_append] using e x (appendPair y 0)
  let h : GroupSp (Fin n) P := ⟨_,symplectic_of_preserves _ sm⟩
  have ha (x : Vec (Fin n) P) : act h x = smallBlock g x :=
    LinearMap.toMatrix'_mulVec (smallBlock g) x
  have eq (y : Vec (Fin (n+1)) P) : act h (prefixVec y) = prefixVec (act g y) := by
    funext i
    let x := act h⁻¹ (J (Fin n) P *ᵥ basis P i)
    have t := (preserved h x (prefixVec y)).trans (e x y).symm
    rw [← ha,show act h x = J (Fin n) P *ᵥ basis P i by
      unfold x; rw [← act_mul,mul_inv_cancel,act_one],partner,partner] at t
    exact t
  refine ⟨h,Subtype.ext ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  change act (extendPair n P h) _ = act g _
  rw [extendPair_act,eq,← fix,append_prefix]

end
end ACSP.Sp
