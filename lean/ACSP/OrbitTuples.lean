import ACSP.OrbitReduction

/-! # One conjugation for all elements, by encoding finite lists as coefficients -/
namespace ACSP.OrbitReduction
open Polynomial Filter Topology
noncomputable section
variable {A L G : Type} [CommRing A] [CommRing L] [IsDomain L] [Group G]
    [TopologicalSpace G] [CompactSpace G]
    (a : G → A →+* A) (one : ∀ x, a 1 x = x) (mul : ∀ g h x, a (g*h) x = a g (a h x))
    (lc : ∀ x, IsLocallyConstant (fun g => a g x))
    (p q : A →+* L) (agree : ∀ x, (∀ g, a g x = x) → p x = q x)


omit [IsDomain L] in
theorem coeff (f : A →+* L) (P : A[X]) (i : ℕ) :
    (mapRingHom f P).coeff i = f (P.coeff i) := coeff_map f i

omit [Group G] [CompactSpace G] in
include lc in
theorem local_polynomial (P : A[X]) :
    IsLocallyConstant (fun g => mapRingHom (a g) P) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h : ∀ᶠ h in 𝓝 g, ∀ i ∈ P.support, a h (P.coeff i) = a g (P.coeff i) :=
    P.support.eventually_all.mpr fun i _ =>
      (IsLocallyConstant.iff_eventually_eq _).mp (lc _) g
  filter_upwards [h] with h e
  apply Polynomial.ext
  intro i
  rw [coeff,coeff]
  by_cases hi : i ∈ P.support
  · exact e i hi
  · rw [notMem_support_iff.mp hi, map_zero, map_zero]

include one mul lc agree

theorem polynomial (P : A[X]) :
    ∃ g, ∀ i, p (a g (P.coeff i)) = q (P.coeff i) := by
  have h := single (fun g => mapRingHom (a g))
    (fun Q => Polynomial.ext fun i => by rw [coeff,one])
    (fun g h Q => Polynomial.ext fun i => by rw [coeff,coeff,coeff,mul])
    (local_polynomial a lc) (mapRingHom p) (mapRingHom q)
    (fun Q fixed => Polynomial.ext fun i => by
      rw [coeff,coeff]
      exact agree _ fun g => by rw [← coeff, fixed]) P
  obtain ⟨g,h⟩ := h
  exact ⟨g,fun i => by rw [← coeff, ← coeff, h,coeff]⟩

theorem simultaneous : ∃ g, ∀ x, p (a g x) = q x := by
  classical
  let U := fun x => {g : G | p (a g x) = q x}
  have closed (x) : IsClosed (U x) := ((lc x).comp p).isClosed_fiber _
  suffices ok : ∀ s : Finset A, (Set.univ ∩ ⋂ x ∈ s, U x).Nonempty by
    obtain ⟨g,_,h⟩ := isCompact_univ.inter_iInter_nonempty U closed ok
    exact ⟨g,Set.mem_iInter.mp h⟩
  intro s
  let n : s → ℕ := fun i => (s.equivFin i).val
  have inj : Function.Injective n := fun _ _ e => s.equivFin.injective (Fin.ext e)
  let P : A[X] := ∑ i : s, monomial (n i) i.val
  have recovers (i : s) : P.coeff (n i) = i.val := by
    unfold P
    rw [finsetSum_coeff]
    simp [coeff_monomial,inj.eq_iff]
  obtain ⟨g,hg⟩ := polynomial a one mul lc p q agree P
  refine ⟨g,Set.mem_univ _,Set.mem_iInter₂.mpr ?_⟩
  intro x hx
  have eq := hg (n ⟨x,hx⟩)
  rw [recovers] at eq
  exact eq

end
end ACSP.OrbitReduction
