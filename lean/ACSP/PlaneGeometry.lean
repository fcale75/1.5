import ACSP.LevelPosition
import ACSP.SpecialPerfect
import ACSP.Position
import ACSP.PlaneKernel
import ACSP.SplitReflection
import ACSP.GeometricRank

/-!
# The character argument for an odd ramified place

Use the same two auxiliary places and the same point reflection for
both restrictions. The first torus belongs to the coordinate subgroup.
The second belongs to the unitary group. The coordinate translation is
only required to be small at the relevant split and division places.
-/
namespace ACSP.OddDivision.PlaneData
open Sp Kernel Detection Filter Topology Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

universe uk uf
variable {k : Type uk}
variable {I P : Type} {G C E L Q W Y Z S R T A N : Type*}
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


variable {Γ P₁ P₂ : Type*} [Group Γ] [Field P₁] [NontriviallyNormedField P₂]
    [CharZero P₁] [CharZero P₂] [CompleteSpace P₂] [IsTopologicalGroup G] [TotallyDisconnectedSpace F] {j : Γ →* F}
    {w : Factor (GroupSp (Fin 3) P₁) G} {v : Factor (GroupSp (Fin 3) P₂) G}
    {s t u : F} {J : Type*} {M B' : J → Type*}
    [∀ i, Group (M i)] [∀ i, Group (B' i)]
    [∀ i, TopologicalSpace (M i)] [∀ i, IsTopologicalGroup (M i)]
    [∀ i, TopologicalSpace (B' i)] [∀ i, IsTopologicalGroup (B' i)]
    [∀ i, TotallyDisconnectedSpace (M i)] [∀ i, TotallyDisconnectedSpace (B' i)]
    {q' : ∀ i, M i →* B' i} [∀ i, CompactSpace (q' i).ker]
    {φ' : ∀ i, M i →* F} {η' : ∀ i, B' i →* G}

theorem from_geometry (onto : Function.Surjective p) (op : IsOpenMap p)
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
    (dense : DenseRange j) (properG : IsProperMap p)
    (ref : SplitReflection p w v s) (coord : SplitTorus p v s t) (unit : SplitTorus p v s u)
    (aw : ∀ i g, (split i).proj (w.incl g) = 1) (ad : ∀ g, div.proj (w.incl g) = 1)
    (K : Subgroup G) (cp : IsCompact (K : Set G))
    (small : (K : Set G) ∈ 𝓝 1) (projV : Continuous v.part)
    (ontoH : Function.Surjective q) (loc : Factor (GroupSp (Fin 2) P₂) D₁)
    (compat : ∀ b, η (loc.incl (loc.proj b)) = v.part (η b))
    (emb : IsEmbedding (η.comp loc.incl)) (inside : p t ∈ (η.comp loc.incl).range)
    (axes : ∀ i, ∀ D : OpenSubgroup G,
      (∀ g, (split i).proj g = 1 → div.proj g = 1 → g ∈ D) → CoordinatePosition j p φ v s D)
    (onto' : ∀ i, Function.Surjective (q' i)) (op' : ∀ i, IsOpenMap (q' i))
    (cont' : ∀ i, Continuous (φ' i)) (sq' : ∀ i a, p (φ' i a) = η' i (q' i a))
    (proper : ∀ i, IsProperMap (q' i))
    [Fact d.t.Prime] [NeZero (2 : ZMod d.t)] {ψ₀ : ZMod d.t → kˣ} {r : d.D.O →+* ZMod d.t}
    (cond : Conductor (d.t : d.D.O) r d.ψ ψ₀)
    (bases : ∀ i, (Split P I →* B' i) → Prop)
    (loc' : ∀ i, Factor (Matrix.SpecialLinearGroup (Fin 3) P₂) (B' i))
    (compat' : ∀ i b, η' i ((loc' i).incl ((loc' i).proj b)) = v.part (η' i b))
    (incl : Matrix.SpecialLinearGroup (Fin 3) P₂ →* G) (emb' : IsEmbedding incl)
    (inside' : p u ∈ incl.range)
    (geo : ∀ U : Set G, IsOpen U → 1 ∈ U →
      FamilyPosition j p φ' η' loc' s incl (fun i =>
        ∃ (σ : Split P I →* B' i) (b : G), b ∈ U ∧ Continuous σ ∧ bases i σ ∧
          ∀ x, η' i (σ x) = b * inLevi d.J x * b⁻¹))
    (tower : ∀ i (σ : Split P I →* B' i), bases i σ →
      ∀ a Y, (∀ h, IsUnit (Y h)) →
        Nonempty (Tower k (q' i) (σ.comp (splitMap d.D.O d.t (2*a) Y))
          (standard d.D.O I d.t (2*a)) d.ht r)) :
    ∀ x : X F p.ker k, x = 0 := by
  have : Group.IsPerfect (GroupSp (Fin 2) P₂) := Sp.perfect
  have : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin 3) P₂) := SplitSL.perfect
  apply d.on_kernel onto op cont square split div es ed cs ct cc cd sd ds central centralR rational
  · intro x nx i U supp
    apply ref.coordinate coord dense properG op onto K cp U _ cont square ontoH loc
      ((axes i U supp).geometry projV square compat emb (LocalPower.symplectic P₂ (Fin 2))
        inside small) x nx
    rintro _ ⟨g,rfl⟩
    exact supp _ (aw i g) (ad g)
  let _ := d.D.compact
  have compact (n : ℕ) : CompactSpace (Standard d.D.O I d.t n) := standard_compact
  have disc (n : ℕ) : TotallyDisconnectedSpace (Standard d.D.O I d.t n) := standard_disconnected
  have : Group.IsPerfect (GroupSp (Fin 3) P₁) := Sp.perfect
  have : Group.IsPerfect (GroupSp (Fin 3) P₂) := Sp.perfect
  have : IsSimpleGroup (GroupSp (Fin 3) P₁ ⧸ Subgroup.center (GroupSp (Fin 3) P₁)) := Sp.simple
  have := w.normal
  have := v.normal
  have := Group.IsPerfect.range w.incl
  have := Group.IsPerfect.range v.incl
  have := w.simple
  obtain ⟨h,proj,gen⟩ := ref.generates unit
  refine d.J.from_geometry (L := Standard d.D.O I d.t) onto op onto' op' cont' sq' proper
    cond d.D.valuation d.ht d.tk d.lim (fun n => standard d.D.O I d.t n)
    (fun i => Admissible d.D.O d.t (bases i)) dense properG ref.centralW ref.centralV
    s _ ref.noncentral (w.conjugates (p s)) u h proj unit.comm gen K cp loc' ?_
    (standard_full _ _ d.ht) ?_
  · intro U opU one n Y units
    refine FamilyPosition.geometry ?_ projV sq' compat' emb'
      (LocalPower.specialLinear P₂ (Fin 3)) inside' small
    exact (geo U opU one).mono fun _ pos =>
      position_at_level _ _ d.J split es w aw pos n Y units
  rintro i a _ ⟨σ,hσ,Y,units,rfl⟩
  exact tower i σ hσ a Y units

end ACSP.OddDivision.PlaneData
