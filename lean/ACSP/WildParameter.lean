import ACSP.WildCohomology
import ACSP.ToralSupport

/-!
# Genericity of the toral parameter

The reciprocity input specifies the value on one element of wild
inertia in each factor, up to a common scalar. This already separates
all the characters of that factor. For every root the homogeneous
cochain complex vanishes in cohomology.
-/
namespace ACSP.Picard
variable {W : Type} [Group W] [TopologicalSpace W] {k T I J : Type*} [Field k] [CommGroup T]
    {t : ℕ} [Fact t.Prime] {δ : I → J → ZMod t → T} {χ : T →* kˣ}

def Generic (α : I → J → W →* kˣ) : Prop :=
  (∀ i, ∀ σ : Equiv.Perm J, (∀ j, α i (σ j) = α i j) → σ = 1) ∧
    ∀ i j l, j ≠ l → Wild.Acyclic (α i j / α i l)

/-- Every root character is already nontrivial on wild inertia. -/
def RamifiedGeneric (N : I → Subgroup W) (α : I → J → W →* kˣ) : Prop :=
  (∀ i j l, j ≠ l → ∃ h ∈ N i, α i j h ≠ α i l h) ∧ Generic α

variable [TopologicalSpace T]

/-- Compatibility of reciprocity with the unit 1+π^(2q+1),
allowing a common twist in each factor. -/
def Reciprocity (N : I → Subgroup W) (δ : I → J → ZMod t → T)
    (α : (T →* kˣ) → I → J → W →* kˣ) : Prop :=
  ∀ χ : T →* kˣ, IsLocallyConstant χ →
    (∀ i j, IsLocallyConstant (α χ i j)) ∧
      ∀ i, ∃ h ∈ N i, ∃ c : kˣ, ∀ j, α χ i j h = c * χ (δ i j 1)

variable [IsTopologicalGroup W]
    {N : I → Subgroup W} [∀ i, (N i).Normal] [∀ i, CompactSpace (N i)]
    [∀ i, TotallyDisconnectedSpace (N i)]
    {α : (T →* kˣ) → I → J → W →* kˣ}

theorem ramified_generic_of_distinct (orders : ∀ i, ∀ H : OpenNormalSubgroup (N i),
    (Nat.card (N i ⧸ H.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (recip : Reciprocity N δ α) (lc : IsLocallyConstant χ)
    (distinct : DistinctOnUnits χ δ) : RamifiedGeneric N (α χ) := by
  obtain ⟨sm,recip'⟩ := recip χ lc
  have sep (i : I) (j l : J) (ne : j ≠ l) : ∃ h ∈ N i, α χ i j h ≠ α χ i l h := by
    obtain ⟨h,mem,c,hc⟩ := recip' i
    exact ⟨h,mem,by rw [hc,hc]; exact fun eq => distinct _ _ _ ne (mul_left_cancel eq)⟩
  refine ⟨sep,?_⟩
  constructor
  · intro i σ h
    apply Equiv.ext
    intro j
    by_contra ne
    obtain ⟨w,_,nw⟩ := sep i (σ j) j ne
    exact nw (DFunLike.congr_fun (h j) w)
  intro i j l ne
  obtain ⟨w,hw,nw⟩ := sep i j l ne
  exact Wild.acyclic (orders i) (((sm i j).prodMk (sm i l)).comp (fun p => p.1 / p.2))
    ⟨w,hw,fun e => nw (div_eq_one.mp e)⟩

theorem generic_of_distinct (orders : ∀ i, ∀ H : OpenNormalSubgroup (N i),
    (Nat.card (N i ⧸ H.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (recip : Reciprocity N δ α) (lc : IsLocallyConstant χ)
    (distinct : DistinctOnUnits χ δ) : Generic (α χ) :=
  (ramified_generic_of_distinct orders recip lc distinct).2

end ACSP.Picard
