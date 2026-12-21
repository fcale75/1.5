import ACSP.PlaneTransport
import ACSP.PlaneFrame
import ACSP.RationalAxis

/-!
# The two restrictions for the quaternionic plane

The map p is the projection from the arithmetic completion. The
coordinate subgroup is the stabilizer of the last basis vector.
For the family of unitary subgroups the reference inclusion is
the special linear Levi, with the same local identification.
-/
namespace ACSP.OddDivision
open Hermitian Hermitian.QuaternionModel Matrix Detection Sp Picard Kernel Depth Topology Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A G T : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t ℓ : ℕ} [Fact t.Prime] [Fact ℓ.Prime]
    {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} {f : PlaneFactors r d v G T}

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {p : E →* G} {j : (B.hermitian d).group →* E} [CharZero D]
    {m n : ℕ} [Fact m.Prime] [Fact n.Prime]

/-- The rational projection at a split place in the chosen coordinates. -/
structure AuxiliaryFactor (p : E →* G) (j : (B.hermitian d).group →* E)
    (x : Place B ℚ_[n]) extends Factor (GroupSp (Fin 3) ℚ_[n]) G where
  atRational : ∀ g, proj (p (j g)) = x.rational d g
  central : Centrality p.ker p incl.range
  emb : IsEmbedding incl
  cont : Continuous toFactor.part

variable {x : Place B ℚ_[n]} {w : Place B ℚ_[m]}
    {b : AuxiliaryFactor p j x} {params : Parameters (Coeff ℓ) t}
    {M : LocalModels ℓ params}

structure CoordinateInput (f : PlaneFactors r d v G T)
    (b : AuxiliaryFactor p j x) (Δ : Subgroup T) where
  H : Type
  C : Type
  [gh : Group H]
  [gc : Group C]
  [th : TopologicalSpace H]
  [ih : IsTopologicalGroup H]
  q : H →* C
  φ : H →* E
  η : C →* G
  onto : Function.Surjective q
  ct : Continuous φ
  square : ∀ a, p (φ a) = η (q a)
  line : ∀ δ ∈ Δ, ∃ u : unitary D, p (j (B.axis d 2 u)) = f.τ δ
  k : B.stabilizer d →* H
  dense : DenseRange k
  diagram : ∀ g, j g.val = φ (k g)
  loc : Factor (GroupSp (Fin 2) ℚ_[n]) C
  compat : ∀ c, η (loc.incl (loc.proj c)) = b.part (η c)
  emb : IsEmbedding (η.comp loc.incl)
  image : (η.comp loc.incl).range = (x.coordinate d).map b.incl
  projection : (F →ₐ[ℚ] ℚ_[t]) → Hermitian.Projection B d (p.comp j)
  splitKer : ∀ i, (projection i).π.ker ≤ (f.split i).proj.ker
  divKer : ∀ i, (projection i).π.ker ≤ f.div.proj.ker
  auxKer : ∀ i, (projection i).π.ker ≤ b.part.ker

attribute [instance] CoordinateInput.gh CoordinateInput.gc CoordinateInput.th CoordinateInput.ih

omit [CharZero D] in
theorem CoordinateInput.rational [T2Space E] {Δ : Subgroup T} (H : CoordinateInput f b Δ)
    (δ : T) (mem : δ ∈ Δ) :
    ∃ a : E, p a = f.τ δ ∧ ∀ h, Commute a (H.φ h) := by
  obtain ⟨u,eq⟩ := H.line δ mem
  exact ⟨_,eq,B.axis_completion d j H.φ H.k H.ct H.dense H.diagram u⟩

omit [IsTopologicalGroup E] in
theorem CoordinateInput.axes {Δ : Subgroup T} (H : CoordinateInput f b Δ)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (norms : SumOfNorms D) (i : F →ₐ[ℚ] ℚ_[t])
    (U : OpenSubgroup G)
    (supp : ∀ g, (f.split i).proj g = 1 → f.div.proj g = 1 → g ∈ U) :
    CoordinatePosition j p H.φ b.toFactor (j (B.basePoint d)) U := by
  refine coordinate_at (H.projection i) h₁ h₂ norms b.cont ?_ (H.auxKer i) ?_
  · exact fun g hg => supp g (H.splitKer i hg) (H.divKer i hg)
  exact fun g hg => ⟨H.k ⟨g,hg⟩,(H.diagram ⟨g,hg⟩).symm⟩

structure UnitaryInput (S : SplitPlaces v G) (b : AuxiliaryFactor p j x)
    (ℓ : ℕ) [Fact ℓ.Prime] where
  H : B.PlaneFrame d → Type
  C : B.PlaneFrame d → Type
  [gh : ∀ i, Group (H i)]
  [gc : ∀ i, Group (C i)]
  [th : ∀ i, TopologicalSpace (H i)]
  [tc : ∀ i, TopologicalSpace (C i)]
  [ih : ∀ i, IsTopologicalGroup (H i)]
  [ic : ∀ i, IsTopologicalGroup (C i)]
  [tdC : ∀ i, TotallyDisconnectedSpace (C i)]
  [td : ∀ i, TotallyDisconnectedSpace (H i)]
  q : ∀ i, H i →* C i
  [cp : ∀ i, CompactSpace (q i).ker]
  φ : ∀ i, H i →* E
  η : ∀ i, C i →* G
  onto : ∀ i, Function.Surjective (q i)
  op : ∀ i, IsOpenMap (q i)
  proper : ∀ i, IsProperMap (q i)
  ct : ∀ i, Continuous (φ i)
  square : ∀ i a, p (φ i a) = η i (q i a)
  loc : ∀ i, Factor (SpecialLinearGroup (Fin 3) ℚ_[n]) (C i)
  compat : ∀ i c, η i ((loc i).incl ((loc i).proj c)) = b.part (η i c)
  projection : Hermitian.Projection B d (p.comp j)
  splitCt : letI := projection.places.topology; ∀ i, (v i).continuousAtPlace
  auxCt : letI := projection.places.topology; x.continuousAtPlace
  rational : ∀ (z : B.PlaneFrame d) g, g ∈ (B.hermitian d).special B.quad.toRingHom z.vectors →
    j g ∈ (φ z).range
  emb : ∀ z, IsEmbedding (η z)
  split : ∀ z i, ((v i).subgroup z).map (S.split i).incl ≤ (η z).range
  aux : ∀ z, ((η z).comp (loc z).incl).range = (x.subgroup z).map b.incl
  tower : ∀ i (σ : Split ℚ_[t] (F →ₐ[ℚ] ℚ_[t]) →* C i), S.BasisAt i (η i) σ →
    ∀ a Y, (∀ h, IsUnit (Y h)) →
      Nonempty (Tower (Coeff ℓ) (q i) (σ.comp (splitMap (PadicInt.subring t) t (2*a) Y))
        (standard (PadicInt.subring t) (F →ₐ[ℚ] ℚ_[t]) t (2*a)) (padic_nz t) PadicInt.toZMod)

attribute [instance] UnitaryInput.gh UnitaryInput.gc UnitaryInput.th UnitaryInput.tc
  UnitaryInput.ih UnitaryInput.ic UnitaryInput.td UnitaryInput.tdC UnitaryInput.cp

namespace UnitaryInput
variable {S : SplitPlaces v G} (L : UnitaryInput S b ℓ)

def bases (z : B.PlaneFrame d) (σ : Split ℚ_[t] (F →ₐ[ℚ] ℚ_[t]) →* L.C z) : Prop :=
  S.BasisAt z (L.η z) σ

omit [IsTopologicalGroup E] [CharZero D] in
theorem nearby [IsTopologicalGroup G] (h₁ : d 1 = 1) (h₂ : d 2 = 1)
    (U : Set G) (op : IsOpen U) (one : 1 ∈ U) :
    NearFrames L.projection L.φ L.η L.loc (b.incl.comp (specialLevi (Fin 3) ℚ_[n]))
      (fun z => ∃ (σ : Split ℚ_[t] (F →ₐ[ℚ] ℚ_[t]) →* L.C z) (g : G),
        g ∈ U ∧ Continuous σ ∧ L.bases z σ ∧ ∀ y, L.η z (σ y) = g * inLevi S.J y * g⁻¹) := by
  let := L.projection.places.topology
  intro V hv
  have h := b.emb.continuous.tendsto 1
  rw [map_one] at h
  have aux := x.nearby h₁ h₂ L.auxCt (show b.incl ⁻¹' V ∈ 𝓝 1 from h hv)
  have split := S.near_at_split h₁ h₂ L.splitCt (op.mem_nhds one)
  obtain ⟨W,hW,sub⟩ := Filter.mem_comap.mp (split.and aux)
  refine ⟨W,hW,fun z hz => ?_⟩
  obtain ⟨⟨a,small,test⟩,c,mem,hc⟩ := sub (show z ∈ _ from hz)
  obtain ⟨σ,ct,base,eq⟩ := S.basis_lift z (L.η z) (L.emb z) (L.split z) a test
  obtain ⟨τ,e⟩ := conjugate_equiv b.incl b.injective (specialLevi (Fin 3) ℚ_[n])
    embedding_specialLevi.injective c (x.subgroup z) hc ((L.η z).comp (L.loc z).incl)
    ((L.emb z).injective.comp (L.loc z).injective) (L.aux z)
  exact ⟨z,⟨σ,_,small,ct,base,eq⟩,L.rational z,b.incl c,mem,τ,e⟩

end UnitaryInput
end
end ACSP.OddDivision
