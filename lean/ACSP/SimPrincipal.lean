import ACSP.Similitudes

/-!
# The principal subgroup used for averaging

The multiplier can be fixed to one throughout the averaging argument.
All averaging is over compact subgroups. The full multiplier is retained
in the ambient group and in the inducing character.
-/
namespace ACSP.Picard.Sim
open Matrix Shear Depth
open scoped Matrix
noncomputable section

variable {F I : Type} [Field F] {O : Subring F} {b : O}

abbrev InvertibleLevel (b : O) := ∀ X : Mat O, IsUnit (1 + b • X)

theorem entry_mul (b : O) (X Y : Mat O) :
    entry b X * entry b Y = entry b (X + (1 + b • X) * Y) := by
  unfold entry
  rw [← map_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,smul_add,add_assoc]

theorem entry_inv (good : InvertibleLevel b) (g : GL (Fin 3) F)
    (X : Mat O) (eq : g.val = entry b X) : ∃ Y, (g⁻¹).val = entry b Y := by
  let C : GL (Fin 3) O := (good X).unit
  have hc : C.val = 1 + b • X := (good X).unit_spec
  have eg : g = GeneralLinearGroup.map O.subtype C := by
    apply Units.ext
    change g.val = O.subtype.mapMatrix C.val
    rw [eq,hc]
    rfl
  have e := C.inv_val
  rw [hc,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul] at e
  have h : C.inv = 1 + b • (-(C.inv * X)) := by
    rw [smul_neg,← sub_eq_add_neg,eq_sub_iff_add_eq]
    exact e
  refine ⟨-(C.inv * X),?_⟩
  rw [eg,← map_inv]
  exact congrArg O.subtype.mapMatrix h

def principal (I : Type) (b : O) (good : InvertibleLevel b) : Subgroup (GroupAt F I) where
  carrier := {g | g.1 = 1 ∧ ∀ i, ∃ X : Mat O, (g.2 i).val = entry b X}
  one_mem' := ⟨rfl, fun _ => ⟨0,by simp [entry]⟩⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨by simp [hx.1,hy.1],fun i => ?_⟩
    obtain ⟨X,hX⟩ := hx.2 i
    obtain ⟨Y,hY⟩ := hy.2 i
    exact ⟨_,by rw [Prod.snd_mul,Pi.mul_apply,Units.val_mul,hX,hY]; exact entry_mul b X Y⟩
  inv_mem' := by
    intro x hx
    refine ⟨by simp [hx.1],fun i => ?_⟩
    obtain ⟨X,hX⟩ := hx.2 i
    exact entry_inv good _ X hX

def blockMap (i : I) : GroupAt F I →* Mat F where
  toFun g := (g.2 i).val
  map_one' := rfl
  map_mul' _ _ := rfl

def blocks (I : Type) (b : O) (good : InvertibleLevel b) :
    Blocks (principal I b good) b I (Fin 3) Fˣ where
  matrix := blockMap
  scalar := MonoidHom.fst _ _
  separate _ _ e h := Prod.ext e (funext fun i => Units.ext (h i))
  scalars := ⊥
  mem _ := Iff.rfl
  lift C := ⟨integral O C,rfl,fun _ => rfl⟩
  unit := good

theorem unipotent (good : InvertibleLevel b) :
    (blocks I b good).Unipotent (upper F I) :=
  fun _ hx => ⟨(mem_upper.mp hx).1,fun i => ((mem_upper.mp hx).2 i).2⟩

theorem integral_blocks (good : InvertibleLevel b) (h : GroupAt F I)
    (mem : h ∈ Set.range (integral O)) (i : I) :
    ∃ C : GL (Fin 3) O, (blocks I b good).matrix i h = O.subtype.mapMatrix C.val := by
  obtain ⟨C,rfl⟩ := mem
  exact ⟨C i,rfl⟩

end
end ACSP.Picard.Sim
