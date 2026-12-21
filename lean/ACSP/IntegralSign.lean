import ACSP.IntegralConjugation

/-!
# Conjugation at a full split level

Compute the conjugation in GL₂ using the split projection.
Normality of the local norm-one group and injectivity on that
group let us read the result back in the adelic group.
-/
namespace ACSP.ClassSet
open Matrix Sp Sp.Line
open scoped Matrix
noncomputable section
variable {P T A : Type*} [Field P] [Group T] [Group A] [TopologicalSpace T]
    [TopologicalSpace A] {e : T →* A} {i : SL P →* T} {Δ : Subgroup T} {Γ : Subgroup A}
    {O : Subring P} {U : Subgroup A} {ε : A → Bool} {c d : Pˣ}

structure FullAt (O : Subring P) (e : T →* A) (i : SL P →* T)
    (c d : Pˣ) (ε : A → Bool) (U : Subgroup A) (π : A →* GL (Fin 2) P) : Prop where
  compatible : ∀ g, (π (e (i g))).val = (twist c g).val
  integral : ∀ u ∈ U, ∀ j l, (π u).val j l ∈ O
  unit : d.inv ∈ O
  determinant : ∀ u ∈ U, ∃ s : Pˣ, s.inv ∈ O ∧
    (π u).val.det = s.val^2 * (representative d (ε u)).val

variable {π : A →* GL (Fin 2) P}

theorem FullAt.lift (L : FullAt O e i c d ε U π)
    (ap : Approximation e i Δ Γ) (x : A) (g h : SL P)
    (eq : (π x).val * (twist c g).val = (twist c h).val * (π x).val) :
    x * e (i g) = e (i h) * x := by
  obtain ⟨z,hz⟩ := ap.normal_p x h
  have t := congrArg (fun a => (π a).val) hz
  simp only [map_mul,Units.val_mul,L.compatible] at t
  have same : π x * π (e (i g)) = π x * π (e (i z)) := Units.ext (by
    rw [Units.val_mul,Units.val_mul,L.compatible,L.compatible,eq,t])
  have f := congrArg Units.val (mul_left_cancel same)
  rw [L.compatible,L.compatible] at f
  have gz : g = z := (twist c).injective (Subtype.ext f)
  rw [gz,hz]

theorem FullAt.conjugations [IsLocalRing O] (L : FullAt O e i c d ε U π)
    (ap : Approximation e i Δ Γ) : Conjugations e U i (Line.integral O c) ε (signs d) := by
  intro u hu
  obtain ⟨s,si,det⟩ := L.determinant u hu
  let r := representative d (ε u)
  have ri : r.inv ∈ O := by
    unfold r representative
    split
    · exact L.unit
    exact O.one_mem
  obtain ⟨l,hl,eq⟩ := remove_det O r s ri si _ (L.integral u hu) det
  obtain ⟨h,rfl⟩ := (twist c).surjective l
  refine ⟨h,(integral_iff O c h).mpr hl,fun g => L.lift ap u g _ ?_⟩
  have id : (twist c (h * signs d (ε u) g * h⁻¹)).val * (twist c h).val =
      (twist c h).val * (twist r (twist c g)).val := by
    change (twist c (h * twist r g * h⁻¹) * twist c h).val =
      (twist c h * twist r (twist c g)).val
    rw [← map_mul,inv_mul_cancel_right,map_mul,twist_comm c r]
  rw [eq,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,scale_twist,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,id]

end
end ACSP.ClassSet
