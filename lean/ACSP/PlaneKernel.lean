import ACSP.PlaneVanishing
import ACSP.Away

/-!
# Vanishing of noninvariant characters on the plane

Use the actual conjugation action on characters of the kernel. Local
centrality supplies the fixed-vector hypotheses. Restriction to the
perpendicular after a small rational translate supplies detection.
-/
namespace ACSP.OddDivision.PlaneData
open Sp Kernel Detection Filter Topology
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

universe uk uf
variable {k : Type uk}
variable {G P I C E L Q W Y Z S R T A N : Type*}
    [Field k] [Group G] [Field P] [TopologicalSpace P]
    [Group E] [Group L] [TopologicalSpace E] [TopologicalSpace L]
    [AddCommGroup W] [Module k W] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module P Z] [TopologicalSpace Z] [Group S] [Group R]
    [Group T] [TopologicalSpace T] [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CommGroup N] {ℓ : ℕ}


variable {F : Type uf} {B D₁ : Type*} [Group F] [Group B] [Group D₁]
    [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace B] [IsTopologicalGroup B]
    [TopologicalSpace G] {p : F →* G} {q : B →* D₁} {φ : B →* F} {η : D₁ →* G}
    [CompactSpace p.ker] (d : PlaneData.{max uk uf} ℓ k G P I C E L Q W Y Z S R T A N)
    [IsTopologicalRing P] [T2Space P] [CharP k ℓ] [IsAlgClosed k] [Fintype I] [Finite C]
    [CharZero P] [ContinuousInv₀ P] [LocallyCompactSpace P]
    [TotallyDisconnectedSpace P] [NeBot (𝓝[≠] (0 : P))] [NeBot (𝓝[≠] (0 : P × Z))]
    [IsTopologicalGroup E] [Nontrivial Z] [LocallyCompactSpace Z] [T2Space Z]
    [TotallyDisconnectedSpace Z] [ContinuousNeg Z]
    [Group.IsPerfect S] [IsSimpleGroup (S ⧸ Subgroup.center S)]
    [Group.IsPerfect R] [IsSimpleGroup (R ⧸ Subgroup.center R)]

theorem on_kernel (onto : Function.Surjective p) (op : IsOpenMap p)
    (cont : Continuous φ) (square : ∀ b, p (φ b) = η (q b))
    (split : I → Factor (GroupSp (Fin 3) P) G) (div : Factor R G)
    (es : ∀ i, (split i).incl = d.J.j i) (ed : div.incl = d.σ)
    (cs : ∀ i, Continuous (d.J.j i)) (ct : Continuous d.τ)
    (cc : ∀ i, Continuous ((split i).incl.comp (split i).proj))
    (cd : Continuous (div.incl.comp div.proj))
    (sd : ∀ i r, (split i).proj (div.incl r) = 1)
    (ds : ∀ i l, div.proj ((split i).incl l) = 1)
    (central : ∀ i, Centrality p.ker p (d.J.j i).range)
    (centralR : Centrality p.ker p d.σ.range)
    (rational : ∀ δ ∈ d.Δ, ∃ a : F, p a = d.τ δ ∧ ∀ b, Commute a (φ b))
    (test : ∀ x : X F p.ker k, x ≠ 0 → ∀ i, ∀ U : OpenSubgroup G,
      (∀ g, (split i).proj g = 1 → div.proj g = 1 → g ∈ U) →
      ∃ a : F, p a ∈ U ∧ restrictX k cont square (onX F p.ker k a x) ≠ 0)
    (exclude : Shear.Exclusion (adelic k onto (ker_inner p)) d.coordinates) :
    ∀ x : X F p.ker k, x = 0 := by
  let ρ := adelic k onto (ker_inner p)
  have sm (x : X F p.ker k) : IsLocallyConstant (fun g => ρ g x) :=
    smooth_adelic onto op (ker_inner p) x
  have : Group.IsPerfect (GroupSp (Fin 3) P) := Sp.perfect
  apply d.vanishing ρ (restrictX k cont square) (fun i x => (sm x).comp_continuous (cs i))
    (fun x => (sm x).comp_continuous ct) _ _ _ _ exclude
  · intro i x fix
    apply (split i).no_fixed onto _ x
    · rwa [es]
    · rw [es]; exact central i
  · intro x fix
    apply div.no_fixed onto _ x
    · rwa [ed]
    · rwa [ed]
  · intro δ h x
    obtain ⟨a,eq,comm⟩ := rational δ h
    rw [← eq]
    exact rational_fixed onto cont square a comm x
  · intro i x nx
    obtain ⟨b,hs,hr,seen⟩ := remove_two ρ sm (split i) div (cc i) cd (sd i) (ds i)
      (restrictX k cont square) x (by
        intro U supp
        obtain ⟨a,ha,nz⟩ := test x nx i U supp
        exact ⟨p a,ha,by unfold ρ; rwa [adelic_apply]⟩)
    rw [es] at hs
    rw [ed] at hr
    exact ⟨b,hs,d.agree ▸ hr d.r₀,seen⟩

end ACSP.OddDivision.PlaneData
