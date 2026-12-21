import ACSP.RescalePlace
import ACSP.Away

/-! # Strong approximation away from one split place

The density input concerns the projection of rational norm-one
points to all factors except p. Restoring the local SL₂ gives the
density statement used on functions. Normality follows from the
two kernel descriptions.
-/
namespace ACSP.ClassSet.SplitCoordinates
open Matrix Sp Sp.Line Detection NumberField Topology
open scoped NumberField.AdeleRing
noncomputable section

variable {F P A T D : Type} [Field F] [NumberField F] [Field P] [TopologicalSpace P]
    [Group A] [TopologicalSpace A] [Group T] [NormedDivisionRing D]
    {e : T →* A} {ν : A →* 𝔸ᶠ[F]ˣ} {i : SL P →* T} {Γ : Subgroup A}
    {w : Factor Dˣ A} (L : SplitCoordinates ν e i 1 w)

def StrongAt (Γ : Subgroup A) : Prop :=
  ∀ x ∈ ν.ker, L.v.proj x = 1 →
    x ∈ closure (L.v.outside '' ((Γ ⊓ ν.ker : Subgroup A) : Set A))

include L in
theorem local_lift {x : A} (h : x ∈ ν.ker) :
    ∃ g, L.v.incl (L.v.proj x) = e (i g) := by
  let g : SL P := ⟨(L.v.proj x).val,L.norm.one (MonoidHom.mem_ker.mp h)⟩
  have eq : SpecialLinearGroup.toGL g = L.v.proj x := Units.ext rfl
  exact ⟨g,by rw [← eq,L.untwisted]⟩

variable (ker : e.range = ν.ker)

include L ker in
theorem local_conjugate (a : A) (g : SL P) : ∃ g', e (i g) * a = a * e (i g') := by
  let x := a⁻¹ * e (i g) * a
  have hx : x ∈ ν.ker := by
    have hi : e (i g) ∈ ν.ker := ker ▸ (show e (i g) ∈ e.range from ⟨_,rfl⟩)
    simpa only [inv_inv] using (inferInstance : ν.ker.Normal).conj_mem _ hi a⁻¹
  have loc : x ∈ L.v.incl.range := by
    have h : e (i g) ∈ L.v.incl.range := ⟨_,L.untwisted g⟩
    simpa only [inv_inv] using L.v.normal.conj_mem _ h a⁻¹
  obtain ⟨b,hb⟩ := loc
  obtain ⟨g',hg'⟩ := L.local_lift hx
  have eq : L.v.incl (L.v.proj x) = x := by rw [← hb,L.v.left]
  rw [eq] at hg'
  exact ⟨g',by rw [← hg']; unfold x; rw [← mul_assoc,mul_inv_cancel_left]⟩

variable [TopologicalSpace T] [IsTopologicalGroup A]

include ker in
theorem approximation (emb : IsEmbedding e) (strong : L.StrongAt Γ) :
    Approximation e i (Γ.comap e) Γ where
  continuous := emb.continuous
  rational _ h := h
  normal a t := by
    have h : e t ∈ ν.ker := ker ▸ (show e t ∈ e.range from ⟨_,rfl⟩)
    obtain ⟨u,hu⟩ := (show a * e t * a⁻¹ ∈ e.range by
      rw [ker]
      exact (inferInstance : ν.ker.Normal).conj_mem _ h _)
    exact ⟨u,by rw [hu,inv_mul_cancel_right]⟩
  normal_p := L.local_conjugate ker
  strong := by
    intro t
    have et : e t ∈ ν.ker := ker ▸ (show e t ∈ e.range from ⟨_,rfl⟩)
    obtain ⟨g,hg⟩ := L.local_lift et
    have small : L.v.outside (e t) ∈ ν.ker := by
      change e t * (L.v.incl (L.v.proj (e t)))⁻¹ ∈ ν.ker
      rw [hg,← ker]
      exact e.range.mul_mem ⟨_,rfl⟩ (e.range.inv_mem ⟨_,rfl⟩)
    have proj : L.v.proj (L.v.outside (e t)) = 1 := by
      change L.v.proj (e t * (L.v.incl (L.v.proj (e t)))⁻¹) = 1
      rw [map_mul,map_inv,L.v.left,mul_inv_cancel]
    let S := {s : T | ∃ δ ∈ Γ.comap e, ∃ b, s = δ * i b}
    have maps : Set.MapsTo (fun a => a * e (i g))
        (L.v.outside '' ((Γ ⊓ ν.ker : Subgroup A) : Set A)) (e '' S) := by
      rintro _ ⟨a,⟨ha,na⟩,rfl⟩
      obtain ⟨b,hb⟩ := L.local_lift na
      obtain ⟨δ,rfl⟩ := (show a ∈ e.range by rw [ker]; exact na)
      refine ⟨δ * i (b⁻¹ * g),⟨δ,ha,_,rfl⟩,?_⟩
      change e (δ * i (b⁻¹ * g)) =
        e δ * (L.v.incl (L.v.proj (e δ)))⁻¹ * e (i g)
      rw [hb,map_mul,map_mul,map_inv,map_mul,map_inv,mul_assoc]
    have hit := maps.closure (continuous_id.mul continuous_const) (strong _ small proj)
    rw [← hg] at hit
    change e t * (L.v.incl (L.v.proj (e t)))⁻¹ * L.v.incl (L.v.proj (e t)) ∈ _ at hit
    rw [inv_mul_cancel_right] at hit
    rw [emb.closure_eq_preimage_closure_image]
    exact hit

end
end ACSP.ClassSet.SplitCoordinates
