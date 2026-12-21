import ACSP.HarmonicLift
import ACSP.HeckePlace

/-! # A finite sum of double cosets inside an open subgroup

For every pair of classes connected by right multiplication by H,
choose one connecting element. Include the entire double coset at
level U, so the sum of translations preserves U-invariance.
-/
namespace ACSP.ClassSet
open DoubleCoset
noncomputable section
variable {A : Type} [Group A] {Γ U H : Subgroup A}

structure Transitions (Γ U H : Subgroup A) where
  I : Type
  [finite : Fintype I]
  step : I → H
  perm : ∀ u ∈ U, ∃ p : Equiv.Perm I, ∀ i, (step (p i)).val⁻¹ * (u * (step i).val) ∈ U
  cover : ∀ a : A, ∀ h : H, ∃ i, mk Γ U (a * (step i).val) = mk Γ U (a * h.val)

attribute [instance] Transitions.finite

variable [TopologicalSpace A] [IsTopologicalGroup A]

theorem transitions [Finite (Classes Γ U)] (op : IsOpen (U : Set A))
    (cp : IsCompact (U : Set A)) (le : U ≤ H) : Nonempty (Transitions Γ U H) := by
  classical
  let J := Classes Γ U × Classes Γ U
  let _ : Fintype J := Fintype.ofFinite J
  have chooseStep (j : J) : ∃ b : H, (∃ h : H, mk Γ U (j.1.out * h.val) = j.2) →
      mk Γ U (j.1.out * b.val) = j.2 := by
    by_cases e : ∃ h : H, mk Γ U (j.1.out * h.val) = j.2
    · exact ⟨_,fun _ => e.choose_spec⟩
    exact ⟨1,fun h => (e h).elim⟩
  choose b hb using chooseStep
  let q (j : J) : HeckePlace U :=
    { L := A
      v := ⟨MonoidHom.id _,MonoidHom.id _,fun _ => rfl,fun x y hy => by
        change y = 1 at hy
        rw [hy]
        exact Commute.one_right _⟩
      a := (b j).val
      level := fun _ h => h
      compact := cp
      op := op }
  let I := (j : J) × ↥(q j).S
  have inside (i : I) : i.2.val ∈ H := by
    obtain ⟨u,hu,v,hv,e⟩ := mem_doubleCoset.mp ((q i.1).inside _ i.2.property)
    rw [e]
    exact H.mul_mem (H.mul_mem (le hu) (b i.1).property) (le hv)
  refine ⟨⟨I,fun i => ⟨_,inside i⟩,?_,?_⟩⟩
  · intro u hu
    choose p hp using fun j => (q j).representatives.permute u hu
    exact ⟨Equiv.sigmaCongrRight p,fun i => hp i.1 i.2⟩
  intro a h
  let j : J := (mk Γ U a,mk Γ U (a*h.val))
  obtain ⟨γ,hγ,u,hu,e⟩ := mk_out_eq_mul Γ U a
  have hit : mk Γ U (j.1.out * (b j).val) = j.2 := by
    apply hb
    refine ⟨⟨_,H.mul_mem (H.inv_mem (le hu)) h.property⟩,?_⟩
    symm
    apply DoubleCoset.eq.mpr
    refine ⟨γ,hγ,1,U.one_mem,?_⟩
    change (mk Γ U a).out * (u⁻¹ * h.val) = γ * (a*h.val) * 1
    rw [e,mul_one,mul_assoc (γ*a),mul_inv_cancel_left,mul_assoc]
  have mem : u*(b j).val ∈ doubleCoset (q j).element U U :=
    mem_doubleCoset.mpr ⟨u,hu,1,U.one_mem,(mul_one _).symm⟩
  obtain ⟨d,⟨hd,hd'⟩,_⟩ := (q j).unique _ mem
  refine ⟨⟨j,⟨d,hd⟩⟩,Eq.trans ?_ hit⟩
  apply DoubleCoset.eq.mpr
  refine ⟨γ,hγ,_,hd',?_⟩
  change (mk Γ U a).out * (b j).val = γ * (a*d) * (d⁻¹ * (u*(b j).val))
  rw [e]
  simp only [mul_assoc,mul_inv_cancel_left]

end
end ACSP.ClassSet
