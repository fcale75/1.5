import ACSP.TorusCenterClassification

/-! # Evaluation at a smooth character

On the character line the action of the inverse limit is the ordinary
group algebra homomorphism on any quotient through which the character
factors. This also works after restricting the ring of operators. -/
namespace ACSP.Picard.TorusAlgebra
open CosetInduction
noncomputable section
variable {T k V W : Type} [CommGroup T] [TopologicalSpace T]
    [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {J K : OpenSubgroup T}
local notation "Q" J:max => T ⧸ OpenSubgroup.toSubgroup J
local notation "A" J:max => MonoidAlgebra k (T ⧸ OpenSubgroup.toSubgroup J)


variable (χ : T →* kˣ)

def quotientValue (sub : J.toSubgroup ≤ χ.ker) : (A J) →ₐ[k] k :=
  MonoidAlgebra.lift k k (Q J)
    ((Units.coeHom k).comp (QuotientGroup.lift J.toSubgroup χ sub))

theorem value_single (sub : J.toSubgroup ≤ χ.ker) (g : T) (c : k) :
    quotientValue χ sub (MonoidAlgebra.single (QuotientGroup.mk g) c) = c * (χ g).val := by
  rw [quotientValue,MonoidAlgebra.lift_single]
  rfl

theorem character_fixed (sub : J.toSubgroup ≤ χ.ker) (x : k) (g : T) (hg : g ∈ J) :
    characterLine χ g x = x := by
  change (χ g).val * x = x
  rw [MonoidHom.mem_ker.mp (sub hg),Units.val_one,one_mul]

theorem character_action (lc : IsLocallyConstant χ) (sub : J.toSubgroup ≤ χ.ker)
    (z : limitRing T k) (x : k) :
    action (characterLine χ) (characterLine_smooth χ lc) z x =
      quotientValue χ sub (z.val J) * x := by
  change act _ _ _ _ = _
  rw [act_at _ _ _ (character_fixed χ sub x)]
  induction z.val J using MonoidAlgebra.induction_linear with
  | zero => rw [apply_zero,map_zero,zero_mul]
  | add a b ha hb => rw [apply_add,map_add,ha,hb,add_mul]
  | single q c =>
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    rw [apply_single,value_single,mul_assoc]
    rfl

def kernel (lc : IsLocallyConstant χ) : OpenSubgroup T where
  toSubgroup := χ.ker
  isOpen' := lc.isOpen_fiber 1

def value (lc : IsLocallyConstant χ) : limitRing T k →+* k :=
  (quotientValue χ (J := kernel χ lc) le_rfl).toRingHom.comp (atLevel _)

theorem value_at (lc : IsLocallyConstant χ) (sub : J.toSubgroup ≤ χ.ker) (z : limitRing T k) :
    value χ lc z = quotientValue χ sub (z.val J) := by
  have h := character_action χ lc (J := kernel χ lc) le_rfl z 1
  rw [character_action χ lc sub,mul_one,mul_one] at h
  exact h.symm

variable {Z : Type} [CommRing Z] (f : Z →+* limitRing T k)

def pull : SmoothCenter T k Z where
  act := fun ρ sm => (action ρ sm).comp f
  commutes := fun ρ sm z => act_commutes ρ sm (f z)
  natural := fun ρ σ sm sn u h z => act_map ρ sm σ sn u h (f z)

theorem pull_character (lc : IsLocallyConstant χ) (z : Z) (x : k) :
    (pull f).act (characterLine χ) (characterLine_smooth χ lc) z x =
      value χ lc (f z) * x :=
  character_action χ lc (J := kernel χ lc) le_rfl (f z) x

theorem pull_value [IsTopologicalGroup T] (lc : IsLocallyConstant χ)
    (sub : J.toSubgroup ≤ χ.ker) (z : Z) :
    torusValue (pull f) χ J z = value χ lc (f z) := by
  rw [← torusValue_eq _ χ lc J sub,pull_character,mul_one]

end
end ACSP.Picard.TorusAlgebra
