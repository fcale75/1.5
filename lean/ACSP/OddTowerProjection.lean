import ACSP.LineEigen

/-! # Projecting to all required binary shear characters at once

The auxiliary place is still unknown when we project. The union of the test
sets over the places above the auxiliary prime is compact. -/
namespace ACSP.Sp.Line
open Matrix Filter Topology Shear Frequency
open scoped Matrix
noncomputable section

variable {P k V : Type*} [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Field k] [AddCommGroup V] [Module k V]
    {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V)
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))
    {K : Set (Binary P)} {a b c : P}

include sm in
theorem project_binary_family [T2Space P] {I : Type*} [Finite I] (lc : IsLocallyConstant ψ)
    (t : ℕ) (tk : (t : k) ≠ 0) (lt : Tendsto (fun m : ℕ => (t : P)^m) atTop (𝓝 0))
    {x : V} (occ : freq add ρ (D c b a) x) (T : I → Set (Binary P))
    (cp : ∀ i, IsCompact (T i)) (s : I → P) :
    ∃ y : V, y ≠ 0 ∧ ∀ i, ∀ X ∈ T i, ρ (limitShear (s i) X) y =
      (ψ (s i * trace (dual a b * X)) : k) • y := by
  let μ := ρ.comp (N (Fin 3) P).subtype
  obtain ⟨H,inc,fin⟩ := enclose add (MulEquiv.refl (N (Fin 3) P)) μ lc (D c b a)
    t tk lt (fun x => (sm x).comp_continuous continuous_subtype_val)
    (⋃ i, binaryBlock (s i) '' T i)
    (isCompact_iUnion fun i => (cp i).image (continuous_binary (s i)))
  obtain ⟨y,ny,hy,_⟩ := Frequency.project μ (traceChar add (D c b a)) H.subtype occ (fin x)
  refine ⟨y,ny,fun i X hx => ?_⟩
  have mem : Sp.n (binaryBlock (s i) X) (binary_sym (s i) X) ∈ H := by
    rw [← shear_eq add]
    exact inc _ (Set.mem_iUnion.mpr ⟨i,X,hx,rfl⟩)
  rw [← binary_trace a b c (s i) X]
  exact hy ⟨_,mem⟩

end
end ACSP.Sp.Line
