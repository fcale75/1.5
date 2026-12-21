import ACSP.SplitCuspidalBasis

/-! # Transporting left differences from the standard spherical level -/
namespace ACSP.ClassSet.Transport
open DoubleCoset
noncomputable section
variable {A K : Type} [Group A] [Field K] {Γ U V : Subgroup A} {a : A}

theorem classDiff_move (h : Transport U V a) (b : A) (f : Classes Γ V → K) :
    classDiff Γ U K b (h.move Γ K f) = right K a (classDiff Γ V K b f) := by
  funext x
  change h.move Γ K f (mk Γ U (b*x)) - h.move Γ K f (mk Γ U x) =
    f (mk Γ V (b*(x*a))) - f (mk Γ V (x*a))
  rw [h.move_mk,h.move_mk,mul_assoc]

end
end ACSP.ClassSet.Transport

namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel Sp.Line OddDivision
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {R : Reciprocity F}
    {K : Type} [Field K] [TopologicalSpace K] {r : Split N K} {O : Subring K} {m : ℕ}
    {cp : IsCompact (U : Set L.H)} {cv : IsCompact (V : Set L.H)}
local notation "K₂" => PadicAlgCl 2
local notation "O₂" => order (PadicAlgCl 2)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

variable {a : L.H}
    (h : Transport U.toSubgroup V.toSubgroup a)
    (away : ∀ v, v ≠ p → (L.factor v).proj a = 1) (ne : r.v ≠ p)

include away ne in
theorem SplitTrace.transport {f : Classes Γ V.toSubgroup → PadicAlgCl 2}
    (hf : SplitTrace N R p r O m cv f) :
    SplitTrace N R p r O m cp (h.move Γ K₂ f) := by
  obtain ⟨ρ,ct,unr,eig,depth⟩ := hf
  refine ⟨ρ,ct,unr,?_,?_⟩
  · intro q t
    rw [h.hecke_move _ _ (same_operator h away cp cv q),h.classDiff_move,eig,
      h.classDiff_move,map_smul]
    rfl
  intro n sc
  have comm (g : GL (Fin 2) K) : Commute a (r.factor.incl g) :=
    ((L.factor r.v).apart (r.chart g) a (away _ ne)).symm
  have eq : h.move Γ K₂ f ∘ DoubleCoset.mk Γ U.toSubgroup =
      right K₂ a (f ∘ DoubleCoset.mk Γ V.toSubgroup) := funext (h.move_mk f)
  rw [eq]
  exact depth_translate comm (depth n sc)

variable {t : ℕ} [Fact t.Prime] {s : Split N ℚ_[t]}
theorem Split.CuspidalAt.trace_basis
    (forms : s.CuspidalAt R Γ r.toPlace GeneralLinearGroup.det (principalGL O m))
    (sq : SquareFactors Γ) [Finite (Classes Γ U.toSubgroup)] (diff : r.v ≠ s.v)
    (z : GL (Fin 2) ℚ_[t])
    (full : ∀ g, integralGL (PadicInt.subring t) g →
       s.factor.incl ((MulAut.conj z).symm g) ∈ U) :
    ∃ (I : Type) (B : Module.Basis I K₂ (Classes Γ U.toSubgroup → K₂)),
      ∀ i, SplitTrace N R s.v r O m cp (B i) := by
  obtain ⟨V,a,cv,mem,tr,off⟩ := s.standard_level z U cp full
  have surj : Function.Surjective (Transport.shiftClasses (U := U.toSubgroup)
      (V := V.toSubgroup) (a := a) Γ) := by
    intro x
    exact ⟨DoubleCoset.mk Γ U.toSubgroup (x.out*a⁻¹),by rw [tr.shift_mk,inv_mul_cancel_right,out_eq']⟩
  have : Finite (Classes Γ V.toSubgroup) := Finite.of_surjective _ surj
  let _ := Fintype.ofFinite (Classes Γ V.toSubgroup)
  let E := {f : Classes Γ V.toSubgroup → K₂ | SplitTrace N R s.v r O m cv f}
  obtain ⟨I,a₀,_,sp,ind⟩ := exists_linearIndependent' K₂ (Subtype.val : E → _)
  rw [Subtype.range_val,show Submodule.span K₂ E = ⊤ from forms.trace_span sq mem] at sp
  let B := Module.Basis.mk ind sp.ge
  refine ⟨I,B.map (tr.move Γ K₂),fun i => ?_⟩
  rw [Module.Basis.map_apply,show B i = (a₀ i).val from Module.Basis.mk_apply _ _ _]
  exact SplitTrace.transport tr off diff (a₀ i).property

end
end ACSP.LocalGroups
