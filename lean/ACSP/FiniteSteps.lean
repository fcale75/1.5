import ACSP.StepNeighborhood

/-!
# Weak approximation for quaternionic isometries

It is enough to obtain one elementary isometry at a single place
and the identity at the other prescribed places. At each place the
conditions on the vector and quaternion are open. Simultaneous
additive approximation supplies the same rational parameters for all.
-/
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
local notation "H₀" => B.hermitian d
variable [CharZero D]

variable (s : Set (HeightOneSpectrum (𝓞 F))) [Finite s] [Nonempty s]

theorem simultaneous {U : ∀ i : s, Set (M.G i.val)}
    (targets : ∀ i : s, T.Hit i.val (U i)) :
    ∃ g, ∀ i : s, T.loc i.val g ∈ U i := by
  choose u W hw go using targets
  let V := B.finitePlaces s
  let R := ∀ i : s, B.completed i.val
  let x : (I → R) × R := (fun j i => (u i).1 j,fun i => (u i).2)
  let h (i : s) (p : (I → R) × R) := (fun j => p.1 j i, p.2 i)
  have c (i : s) : Continuous (h i) :=
    (continuous_pi fun j => (continuous_apply i).comp
      ((continuous_apply j).comp continuous_fst)).prodMk ((continuous_apply i).comp continuous_snd)
  have hw' : ∀ᶠ p in 𝓝 x, ∀ i : s, h i p ∈ W i :=
    eventually_all.mpr fun i => (c i).continuousAt (hw i)
  let res := Prod.map (Pi.map fun _ : I => V.f) V.f
  have full : DenseRange res := (DenseRange.piMap fun _ => V.denseRange).prodMap V.denseRange
  obtain ⟨_,hit,⟨w,z⟩,rfl⟩ := mem_closure_iff_nhds.mp (full x) _ hw'
  obtain ⟨i⟩ := ‹Nonempty s›
  obtain ⟨ne,_⟩ := go i w z (hit i)
  exact ⟨(step_parameter («H» := B.hermitian d) w z ne).element,fun j => (go j w z (hit j)).choose_spec⟩

theorem weak_finite :
    DenseRange (fun g : (B.hermitian d).group => fun i : s => T.loc i.val g) := by
  classical
  let f := MonoidHom.pi fun i : s => T.loc i.val
  let R := f.range.topologicalClosure
  have factors (i : s) :
      Subgroup.map (MonoidHom.mulSingle (fun j : s => M.G j.val) i) ⊤ ≤ R := by
    let m := MonoidHom.mulSingle (fun j : s => M.G j.val) i
    let S := R.comap (m.comp (T.model i.val).symm.toMonoidHom)
    have steps : HasSteps S := by
      intro w a b e
      change Pi.mulSingle i ((T.model i.val).symm e.element) ∈ closure (Set.range f)
      apply mem_closure_iff_nhds.mpr
      intro W near
      rw [nhds_pi,Filter.mem_pi] at near
      obtain ⟨D,_,U,hu,small⟩ := near
      have pick (j : s) : T.Hit j.val (U j) := by
        have n := hu j
        by_cases eq : j = i
        · subst j
          rw [Pi.mulSingle_eq_same] at n
          exact T.step_hit _ e n
        rw [Pi.mulSingle_eq_of_ne eq] at n
        exact T.identity_hit _ n
      obtain ⟨g,hg⟩ := T.simultaneous s pick
      exact ⟨f g,small (fun j _ => hg j),g,rfl⟩
    have char : CharZero (B.completed i.val) := (B.finitePlaces s).charA i
    rintro _ ⟨x,_,rfl⟩
    have sub : T.model i.val x ∈ S := by rw [steps.full]; trivial
    change m ((T.model i.val).symm (T.model i.val x)) ∈ R at sub
    rwa [MulEquiv.symm_apply_apply] at sub
  exact fun x => Subgroup.pi_le_iff.mpr factors (show x ∈ Subgroup.pi Set.univ
    (fun i : s => (⊤ : Subgroup (M.G i.val))) from fun _ _ => trivial)

end IsometryFactors
end
end ACSP.Arithmetic
