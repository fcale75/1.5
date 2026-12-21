import ACSP.LocalQuotientEmbedding

/-! # Every simple quotient of the local translates is a tensor factor -/
namespace ACSP.ClassSet
open Filter Topology Weil Detection Picard Module
open scoped TensorProduct MonoidAlgebra
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* E ≃ₗ[K] E)

variable [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace G]
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G]
    (inc : Continuous v.incl) (sm : Smooth π)
    (irr : ∀ W, Stable π W → W ≠ ⊥ → W = ⊤)
    {U : OpenSubgroup G} (cp : IsCompact (U : Set G))
    {x : X} (hx : x ∈ fixedSpace (π.comp v.incl) U.toSubgroup) (nx : x ≠ 0)
variable [LocallyCompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    (pr : Continuous v.proj) (ad : Admissible π)

variable [IsAlgClosed K] [CharZero K]
variable (Q : SimpleQuotient (π.comp v.incl) x)
local notation "C" => cyclic (π.comp v.incl) x
local notation "V" => (cyclic (π.comp v.incl) x ⧸ Q.N)

include inc sm irr cp hx nx pr ad in
theorem quotient_tensor_factor :
    Smooth Q.σ ∧ Admissible Q.σ ∧ IsTensorFactor v π Q.σ := by
  have : Nontrivial X := ⟨x,0,nx⟩
  obtain ⟨W,nt,σ,_,finite,simple,_,cover,_⟩ := smooth_tensor_factor v π inc sm irr cp hx nx pr ad
  obtain ⟨j,inj,eq⟩ := local_quotient_embedding v π σ Q simple cover
  let z := Q.N.mkQ (generator (π.comp v.incl) x)
  have nz : z ≠ 0 := Q.nz
  have : Nontrivial (V) := ⟨z,0,nz⟩
  have adm : Admissible Q.σ := by
    intro H k
    have := finite H k
    let i := j.domRestrict (fixedSpace Q.σ H.toSubgroup)
    have fix (y : fixedSpace Q.σ H.toSubgroup) : i y ∈ fixedSpace σ H.toSubgroup := by
      intro g hg
      change σ g (j y.val) = j y.val
      rw [← eq,y.property g hg]
    exact FiniteDimensional.of_injective (i.codRestrict _ fix)
      (fun _ _ h => Subtype.ext (inj (congrArg (fun w : fixedSpace σ H.toSubgroup => w.val) h)))
  have sn : Smooth Q.σ := Q.smooth (fun y => (sm y).comp_continuous inc)
  refine ⟨sn,adm,?_⟩
  have := adm U cp
  have w : ∃ t ∈ fixedSpace Q.σ U.toSubgroup, t ≠ 0 := by
    refine ⟨z,?_,nz⟩
    intro g hg
    unfold z
    rw [Q.act]
    exact congrArg Q.N.mkQ (Subtype.ext (hx g hg))
  obtain ⟨l,il,ilaw⟩ : ∃ l : W →ₗ[K] X, Function.Injective l ∧
      ∀ g y, l (σ g y) = π (v.incl g) (l y) := by
    by_contra! no
    have bot : copies v π σ ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,i,h,y,rfl⟩
      obtain ⟨g,t,bad⟩ := no l i
      exact (bad (h g t)).elim
    exact nx (show x ∈ (⊥ : Submodule K X) from bot (by rw [cover]; trivial))
  have intertwine (g : G) (y : V) : (l.comp j) (Q.σ g y) = π (v.incl g) ((l.comp j) y) := by
    rw [LinearMap.comp_apply,eq,ilaw]; rfl
  have all := local_isotypic irr (l.comp j) (il.comp inj) intertwine z
    (fun h => nz ((il.comp inj) (h.trans (map_zero (l.comp j)).symm)))
  exact tensor_factor_of_fixed v π Q.σ w inc pr sm ad irr sn Q.irreducible all

end
end ACSP.ClassSet
