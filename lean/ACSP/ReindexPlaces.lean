import ACSP.ReindexIsometries

/-! # Relabeling the finite local groups and the rational diagonal -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
namespace IsometryFactors
variable (T : IsometryFactors B d M) (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "A" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "C" => B.localModel (σ)
local notation "H" => completedForm B d v

variable {J : Type} [Fintype J] [DecidableEq J] (e : J ≃ I)

omit [DecidableEq I] [DecidableEq J] in
theorem relabel_topology : IsInducing (fun g => (((C).reindex (localDiagonal d (σ)) e
    (T.model v g)).val : (J → A) → J → A)) := by
  let r : ((J → A) → J → A) → ((I → A) → I → A) :=
    fun f x => f (x ∘ e) ∘ e.symm
  have ct : Continuous r := continuous_pi fun x => continuous_pi fun i =>
    continuous_apply_apply (x ∘ e) (e.symm i)
  refine IsInducing.of_comp ?_ ct ?_
  · exact continuous_pi fun x => continuous_pi fun j =>
      (continuous_apply_apply (x ∘ e.symm) (e j)).comp (T.topology v).continuous
  change IsInducing (fun g : M.G v => fun x : I → A =>
    (T.model v g).val ((x ∘ e) ∘ e.symm) ∘ e ∘ e.symm)
  simp only [Function.comp_def,Equiv.apply_symm_apply]
  exact T.topology v

def relabel : IsometryFactors B (d ∘ e) M where
  model w := (T.model w).trans ((B.localModel (algebraMap F (w.adicCompletion F))).reindex
    (localDiagonal d (algebraMap F (w.adicCompletion F))) e)
  topology w := T.relabel_topology w e

omit [DecidableEq I] [DecidableEq J] in
theorem relabel_apply (g : M.G v) (x : J → A) :
    ((T.relabel e).model v g).val x = (T.model v g).val (x ∘ e.symm) ∘ e := rfl

theorem relabel_integral (g : M.G v) :
    (T.relabel e).integral v g ↔ T.integral v g := by
  unfold integral
  simp only [relabel_apply,reindex_basis,Function.comp_apply]
  exact ⟨fun h i j => by simpa using h (e.symm i) (e.symm j),fun h i j => h (e i) (e j)⟩

theorem relabel_standard (std : T.standard) : (T.relabel e).standard := by
  filter_upwards [std] with w h
  intro g
  rw [h,T.relabel_integral,T.relabel_integral]

theorem relabel_diagonal (std : T.standard) (g : (B.hermitian d).group) :
    (T.relabel e).diagonal (T.relabel_standard e std) (B.reindex d e g) = T.diagonal std g := by
  apply RestrictedProduct.ext
  intro w
  apply ((T.relabel e).model w).injective
  change (T.relabel e).model w ((T.relabel e).loc w (B.reindex d e g)) =
    (B.localModel (algebraMap F (w.adicCompletion F))).reindex
      (localDiagonal d (algebraMap F (w.adicCompletion F))) e (T.model w (T.loc w g))
  rw [loc_apply,T.loc_apply,B.local_reindex]

end IsometryFactors
end
end ACSP.Arithmetic
