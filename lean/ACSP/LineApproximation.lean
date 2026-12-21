import ACSP.LineMatrices

/-!
# Strong approximation on the definite line

In the norm-one group the missing local factor is exactly the copy
of SL₂. Restore this component after approximating off the place.
-/
namespace ACSP.LocalGroups.Split
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet Sp.Line FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F D K : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} [Field K] [TopologicalSpace K]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    (p : LocalGroups.Split N K) {i : SL K →* N.ν.ker}
    (e : ∀ g, p.factor.incl (SpecialLinearGroup.toGL g) = (i g).val)
local notation "T" => N.ν.ker

variable (R : Points B N)

def strong : Prop :=
  ∀ g ∈ N.ν.ker, p.factor.proj g = 1 →
    g ∈ closure (Set.range fun u : unitary D => p.factor.outside (R.normOne u).val)

include e in
theorem lift_at (x : T) : ∃ g, p.factor.incl (p.factor.proj x.val) = (i g).val := by
  let g : SL K := ⟨(p.factor.proj x.val).val,p.determinant.one
    (MonoidHom.mem_ker.mp x.property)⟩
  have eq : SpecialLinearGroup.toGL g = p.factor.proj x.val := Units.ext rfl
  exact ⟨g,by rw [← eq,e]⟩

include e in
theorem strong_approximation (h : p.strong R) :
    Approximation N.ν.ker.subtype i R.normOne.range R.diagonal.range where
  continuous := continuous_subtype_val
  rational := by
    rintro _ ⟨u,rfl⟩
    exact ⟨Unitary.toUnits u,rfl⟩
  normal a t := ⟨⟨_,(inferInstance : N.ν.ker.Normal).conj_mem _ t.property a⟩,inv_mul_cancel_right _ _⟩
  normal_p a g := by
    let y : T := ⟨a⁻¹ * (i g).val * a,by
      simpa only [inv_inv] using (inferInstance : N.ν.ker.Normal).conj_mem _ (i g).property a⁻¹⟩
    have loc : y.val ∈ p.factor.incl.range := by
      have mem : (i g).val ∈ p.factor.incl.range := ⟨_,e g⟩
      simpa only [inv_inv] using p.factor.normal.conj_mem _ mem a⁻¹
    obtain ⟨s,hs⟩ := loc
    obtain ⟨g',hg⟩ := p.lift_at e y
    have eq : p.factor.incl (p.factor.proj y.val) = y.val := by rw [← hs,p.factor.left]
    rw [eq] at hg
    refine ⟨g',?_⟩
    change (i g).val * a = a * (i g').val
    rw [← hg]
    exact (by change _ = a * (a⁻¹ * (i g).val * a); rw [← mul_assoc,mul_inv_cancel_left])
  strong := by
    intro t
    obtain ⟨g,hg⟩ := p.lift_at e t
    let X := {x : T | ∃ δ ∈ R.normOne.range, ∃ b, x = δ * i b}
    have m : Set.MapsTo (fun a => a * (i g).val)
        (Set.range fun u : unitary D => p.factor.outside (R.normOne u).val)
        (Subtype.val '' X) := by
      rintro _ ⟨u,rfl⟩
      obtain ⟨b,hb⟩ := p.lift_at e (R.normOne u)
      refine ⟨R.normOne u * i (b⁻¹*g),⟨_,⟨u,rfl⟩,_,rfl⟩,?_⟩
      change (R.normOne u).val * (i (b⁻¹*g)).val =
        (R.normOne u).val * (p.factor.incl (p.factor.proj (R.normOne u).val))⁻¹ * (i g).val
      rw [hb,map_mul,map_inv,mul_assoc]
      rfl
    have small : p.factor.outside t.val ∈ N.ν.ker := by
      change t.val * (p.factor.incl (p.factor.proj t.val))⁻¹ ∈ _
      rw [hg]
      exact N.ν.ker.mul_mem t.property (N.ν.ker.inv_mem (i g).property)
    have pr : p.factor.proj (p.factor.outside t.val) = 1 := by
      change p.factor.proj (t.val * (p.factor.incl (p.factor.proj t.val))⁻¹) = 1
      rw [map_mul,map_inv,p.factor.left,mul_inv_cancel]
    have hit := m.closure (continuous_id.mul continuous_const) (h _ small pr)
    rw [← hg] at hit
    change t.val * (p.factor.incl (p.factor.proj t.val))⁻¹ * p.factor.incl (p.factor.proj t.val) ∈ _ at hit
    rw [inv_mul_cancel_right] at hit
    rw [closure_subtype]
    exact hit

end
end ACSP.LocalGroups.Split
