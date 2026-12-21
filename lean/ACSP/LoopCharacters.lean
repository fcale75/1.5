import ACSP.PathIntegrals

/-! # Characters at all basepoints

The second condition identifies the characters at the two ends of a
path by conjugation. It makes pullback independent of any basepoint. -/
namespace ACSP.Picard.Singular
open scoped unitInterval
noncomputable section
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
    {x y z : X}
local notation "Q" => Path.Homotopic.Quotient
open Path.Homotopic.Quotient

def loopCharacters (X k : Type) [TopologicalSpace X] [Field k] :
    Submodule k (∀ x : X, FundamentalGroup X x → k) where
  carrier := {χ | (∀ x (p q : Q x x), χ x (p.trans q) = χ x p + χ x q) ∧
    ∀ x y (s : Q x y) (p : Q y y), χ x (s.trans (p.trans s.symm)) = χ y p}
  zero_mem' := ⟨fun _ _ _ => (zero_add _).symm,fun _ _ _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb
    constructor
    · intro x p q
      simp only [Pi.add_apply,ha.1,hb.1,add_add_add_comm]
    intro x y s p
    simp only [Pi.add_apply,ha.2,hb.2]
  smul_mem' := by
    intro r a ha
    constructor
    · intro x p q
      simp only [Pi.smul_apply,ha.1,smul_add]
    intro x y s p
    simp only [Pi.smul_apply,ha.2]

def loopHom (χ : loopCharacters X k) (x : X) :
    FundamentalGroup X x →* Multiplicative k where
  toFun p := Multiplicative.ofAdd (χ.val x p)
  map_one' := by
    have eq := χ.property.1 x (refl x) (refl x)
    rw [refl_trans] at eq
    exact congrArg Multiplicative.ofAdd (add_left_cancel (eq.symm.trans (add_zero _).symm))
  map_mul' p q := congrArg Multiplicative.ofAdd
    ((χ.property.1 x q p).trans (add_comm _ _))

def loopIntegral (X k : Type) [TopologicalSpace X] [Field k] :
    cocycles X k →ₗ[k] loopCharacters X k where
  toFun w := ⟨fun _ p => pathIntegral w p,fun _ p q => integral_trans w p q,by
    intro x y s p
    dsimp only
    rw [integral_trans,integral_trans,integral_reverse]
    abel⟩
  map_add' a b := by
    apply Subtype.ext
    funext x p
    obtain ⟨p,rfl⟩ := mk_surjective (FundamentalGroup.toPath p)
    rfl
  map_smul' r a := by
    apply Subtype.ext
    funext x p
    obtain ⟨p,rfl⟩ := mk_surjective (FundamentalGroup.toPath p)
    rfl

def loops (X k : Type) [TopologicalSpace X] [Field k] :
    H1 X k →ₗ[k] loopCharacters X k :=
  (boundary X k).range.liftQ (loopIntegral X k) (by
    rintro _ ⟨f,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext x p
    obtain ⟨p,rfl⟩ := mk_surjective (FundamentalGroup.toPath p)
    change f (p 1) - f (p 0) = 0
    rw [p.source,p.target,sub_self])

theorem loops_natural (f : C(X,Y)) (u : H1 Y k) (x : X) (p : FundamentalGroup X x) :
    (loops X k (pullback f k u)).val x p =
      (loops Y k u).val (f x) (FundamentalGroup.map f x p) := by
  obtain ⟨w,rfl⟩ := (boundary Y k).range.mkQ_surjective u
  obtain ⟨p,rfl⟩ := mk_surjective (FundamentalGroup.toPath p)
  rfl

theorem loops_injective : Function.Injective (loops X k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  apply periods_detect
  intro p
  obtain ⟨w,rfl⟩ := (boundary X k).range.mkQ_surjective u
  let a := (anchor_joined (p 0)).symm.somePath
  let b := (anchor_joined (p 1)).symm.somePath.cast (same_anchor p) rfl
  let q : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
  let l := (mk a).trans ((mk q).trans (mk b).symm)
  have eq : pathIntegral w l = 0 :=
    congrFun (congrFun (congrArg Subtype.val h) _) l
  unfold l at eq
  rw [integral_trans,integral_trans,integral_reverse] at eq
  change w.val (spoke (p 0)) + (w.val p + -w.val (spoke (p 1))) = 0 at eq
  change w.val p - (w.val (spoke (p 1)) - w.val (spoke (p 0))) = 0
  linear_combination eq

end
end ACSP.Picard.Singular
