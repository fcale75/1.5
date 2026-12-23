import ACSP.EulerLocalDenominator
namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
set_option maxHeartbeats 2400000
variable {X Y : Scheme.{0}} {M N L : X.Modules} {U : X.Opens}

open TopologicalSpace
variable (P : ℕ → X.Modules) (t : ∀ m, 0 < m → Γ(P m,⊤)) (U : X.Opens)
    (localEq : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ IsAffineOpen V ∧
      ∃ a : Γ(X,V), X.basicOpen a = V ⊓ U ∧
        ∀ m (hm : 0 < m), ∃ e, FrameOn (P m) V e ∧
          LocalFrameMap.res _ le_top (t m hm) = a^m • e)

include localEq in
theorem extend_powers [CompactSpace X] [AlgebraicGeometry.IsIntegral X]
    (ne : (U : Set X).Nonempty) (b : Γ(X,U)) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ hm : 0 < m, ∃ z : Γ(P m,⊤),
      LocalFrameMap.res _ (show U ≤ ⊤ from le_top) z = b • LocalFrameMap.res _ (show U ≤ ⊤ from le_top) (t m hm) := by
  classical
  choose V mem aff a cut frame using localEq
  obtain ⟨J,cov⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,mem x⟩)
  have sub : ⊤ ≤ ⨆ i : J, V i.val := by
    intro x _
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,h⟩
  choose n hn using fun i => local_denominator (aff i) (a i) (cut i) b
  refine ⟨J.sup n,fun m h hm => ?_⟩
  choose e he eq using fun i : J => frame i.val m hm
  choose z hz using fun i : J => hn i.val m
    ((Finset.le_sup (f := n) i.property).trans h) (P m) (e i) (t m hm) (eq i)
  exact LineExtension.glue (fun i : J => V i.val) (fun _ => le_top) sub
    (fun i => ⟨e i,he i⟩) le_top ne _ z hz

include localEq in
theorem common_power [CompactSpace X] [AlgebraicGeometry.IsIntegral X]
    (ne : (U : Set X).Nonempty) {G : Type} [Fintype G] (b : G → Γ(X,U)) :
    ∃ (m : ℕ) (hm : 0 < m), ∀ i, ∃ z : Γ(P m,⊤),
      LocalFrameMap.res _ (show U ≤ ⊤ from le_top) z = b i • LocalFrameMap.res _ (show U ≤ ⊤ from le_top) (t m hm) := by
  choose n hn using fun i => extend_powers P t U localEq ne (b i)
  exact ⟨Finset.univ.sup n + 1,Nat.succ_pos _,fun i => hn i _
    ((Finset.le_sup (f := n) (Finset.mem_univ i)).trans (Nat.le_succ _)) _⟩

end
end ACSP.Polarization.Euler
