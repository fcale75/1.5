import ACSP.SimPadic

/-!
# The action at consecutive levels

The special linear group at depth 2q+1 normalizes the general
linear principal group at depth 2q+2. The kernel of the reduction of
its leading coefficient belongs to that deeper group.
-/
namespace ACSP.Picard.Sim
open Matrix Depth Shear
open scoped Matrix
noncomputable section
variable {F I : Type} [Field F] {O : Subring F} {b : O} (good : InvertibleLevel b)

theorem normal_integral (C : I → GL (Fin 3) O) (x : GroupAt F I)
    (mem : x ∈ Sim.principal I _ good) :
    (integral O C)⁻¹ * x * integral O C ∈ Sim.principal I _ good := by
  refine ⟨by simp [mem.1],fun i => ?_⟩
  obtain ⟨X,hX⟩ := mem.2 i
  refine ⟨(C i).inv * X * (C i).val,?_⟩
  let f := GeneralLinearGroup.map (n := Fin 3) O.subtype
  change ((f (C i))⁻¹ * x.2 i * f (C i)).val = _
  rw [← map_inv,Units.val_mul,Units.val_mul,hX]
  change O.subtype.mapMatrix (C i).inv * entry b X * O.subtype.mapMatrix (C i).val = _
  rw [entry,entry,← map_mul,← map_mul,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,
    (C i).inv_val,Matrix.mul_smul,Matrix.smul_mul]

variable {t q : ℕ} [Fact t.Prime]

theorem normal_next (h : J t I q) (x : GroupAt ℚ_[t] I) (mem : x ∈ P t I (2*q+1)) :
    (inclusion t I q h)⁻¹ * x * inclusion t I q h ∈ P t I (2*q+1) := by
  let C := fun i => SpecialLinearGroup.toGL (h i).val
  have e : inclusion t I q h = integral (PadicInt.subring t) C :=
    Prod.ext rfl (funext fun _ => Units.ext rfl)
  rw [e]
  exact normal_integral (invertible t (2*q+1)) C x mem

theorem next_block (i : I) (X : Mat (PadicInt.subring t)) :
    ((D t I q).block i ((t:PadicInt.subring t)^(q+1) • X)).val ∈ P t I (2*q+1) := by
  let B := D t I q
  let a := (t:PadicInt.subring t)^(q+1)
  refine ⟨B.scalar_block _ _,fun j => ?_⟩
  change ∃ Y, B.matrix j (B.block i (a • X)).val = entry _ Y
  by_cases e : j = i
  · subst j
    refine ⟨X,?_⟩
    rw [B.at_block,entry,entry,← mul_smul,← pow_add,show q+1+(q+1) = 2*q+1+1 by omega]
  exact ⟨0,by rw [B.off_block _ _ e]; simp [entry]⟩

abbrev red (t : ℕ) [Fact t.Prime] (I : Type) (q : ℕ) :=
  (M t I q).reduction (padic_nz t) PadicInt.toZMod

theorem next_reduction {h : J t I q} (mem : h ∈ (red t I q).ker) :
    inclusion t I q h ∈ P t I (2*q+1) := by
  let O := PadicInt.subring t
  let L := M t I q
  have z (i : I) (a b : Fin 3) : PadicInt.toZMod (p := t) (L.integralY h i a b) = 0 :=
    congrArg (fun x : Multiplicative (I → Mat (ZMod t)) => x.toAdd i a b)
      (MonoidHom.mem_ker.mp mem)
  refine ⟨rfl,fun i => ?_⟩
  have div (a b : Fin 3) : (t:O) ∣ L.integralY h i a b := residue_divisible _ (z i a b)
  choose y hy using div
  have e : L.integralY h i = (t:O) • of y := Matrix.ext hy
  refine ⟨of y,?_⟩
  change L.val i h = entry ((t:O)^(2*q+1+1)) (of y)
  rw [L.formula,entry,pow_succ _ (2*q+1),mul_smul,← e,mapped_formula]
  rfl

end
end ACSP.Picard.Sim
