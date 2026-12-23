import ACSP.HurwitzHeckeCharacters

/-! # The lower bounds inside the simultaneous degree eigenspace -/
namespace ACSP.Hurwitz.Hecke
open Words FiniteModel ACSP.Hurwitz.Arithmetic.ResiduePencil groupCohomology
open LevelSpace CentralRestriction
noncomputable section
variable {k G : Type} [Field k] [CharP k 2] [Group G] {N : Subgroup H} [N.Normal]
    (R : Reduction N G) (t : k) (root : t^2+t+1 = 0)
set_option maxHeartbeats 2800000

open Module FixedLine CubicDescent

def fixedBinary (N : Subgroup H) [N.Normal] : Submodule F (Characters N) where
  carrier := {a | ∀ g ∈ cubic.ker, ∀ n : N, a (.ofMul (conjugate N g n)) = a (.ofMul n)}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {a b} ha hb g hg n => by rw [AddMonoidHom.add_apply,ha g hg,hb g hg];rfl
  smul_mem' := fun r a ha g hg n => by rw [AddMonoidHom.smul_apply,ha g hg];rfl

def bounds (p : ℕ) : Prop :=
  p^3 + 1 ≤ finrank F (binary R t root) ∧
    p^3 - 1 ≤ finrank F ((binary R t root).map (fixedBinary N).mkQ)

variable {L : Type} [Field L] [Fintype L] (C : CentralQuotient L G) (D : Formulas L k)
local notation "V" => R.coefficients (evenAction C D) (character t root)
local notation "W" => R.coefficients (simpleAction C D) (character t root)

omit [N.Normal] in
theorem large (U : Submodule k (V)) (h : stable (V) U) (ne : U ≠ ⊥) :
    finrank k (V) - 1 ≤ finrank k U := by
  classical
  let U' : Submodule k (Y L k) := U
  have sub : (includeS L k).range ≤ U' := contains_simple C D U' (R.untwist_stable t root _ U h) ne
  have n := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inclusion_injective] at n
  have a := size (k := k) C
  have b := (dimensions L k C.two).1
  exact (show finrank k (Y L k) - 1 ≤ finrank k (S L k) by omega).trans n

omit [N.Normal] in
theorem moves : ∃ g ∈ cubic.ker, ∃ v : V, (V).ρ g v ≠ v := by
  by_contra! h
  have fixed (b : G) : evenAction C D b (FiniteModel.point L k) = FiniteModel.point L k := by
    obtain ⟨s,hs⟩ := R.onto (1,b)
    have a : cubic s = 1 := congrArg Prod.fst hs
    have r : R.p s = b := congrArg Prod.snd hs
    have e := h s (MonoidHom.mem_ker.mpr a) (FiniteModel.point L k)
    change t^(cubic s).toAdd.val • evenAction C D (R.p s) (FiniteModel.point L k) = _ at e
    rw [a,r,show (1:C₃).toAdd.val = 0 from rfl,pow_zero,one_smul] at e
    exact e
  have h0 := FiniteModel.no_fixed C D _ fixed
  have e : delta L k 0 = 0 := congrFun (congrArg Subtype.val h0) 0
  exact one_ne_zero ((delta_zero).symm.trans e)

theorem from_tables [Finite G] (small : Fintype.card L = 3 ∨ Fintype.card L = 5)
    (tab : Tables R C D t root) : bounds R t root (Fintype.card L) := by
  classical
  obtain ⟨dim,test⟩ := first_table _ small _ tab.first
  have zero := twisted_simple R C D t root test
  have := R.index
  have : FiniteDimensional F (Characters N) := level_finite N
  have := R.coefficients_finite (evenAction C D) (character t root)
  have := R.coefficients_finite (simpleAction C D) (character t root)
  have ne := LevelData.nontrivial root
  obtain ⟨a⟩ := (R.twisted t (evenAction C D) root).twist_exists ne
  obtain ⟨b⟩ := (R.twisted t (simpleAction C D) root).twist_exists ne
  let j : (W) →ₗ[k] (V) := includeS L k
  have eq (g : H) (v : W) : (V).ρ g (j v) = j ((W).ρ g v) := by
    revert v
    change ∀ v : S L k, t^(cubic g).toAdd.val • evenAction C D (R.p g) (includeS L k v) =
      includeS L k (t^(cubic g).toAdd.val • simpleAction C D (R.p g) v)
    intro v
    rw [FiniteModel.equiv,map_smul]
  obtain ⟨f,sp⟩ := spans_even a dim j inclusion_injective eq (no_character b zero)
    (fun U h hit => full C D U (R.untwist_stable t root _ U h) hit)
  obtain ⟨s,gen,p,_⟩ := R.lift_unit
  have scalar := R.scalar t root (evenAction C D) s gen p
  have eig := eigen R t root C D test f
  have hi := eigen_total R t root f.val f.property eig sp s (Reduction.nz t root) ne scalar
  have lo := eigen_modulo_fixed R t root f.val f.property eig sp s (Reduction.nz t root)
    ne scalar cubic.ker (moves R t root C D) (large R t root C D) (fixedBinary N)
      (fun _ ha => ha)
  have n : 2 * finrank k (V) = Fintype.card L^3+1 := size (k := k) C
  exact ⟨by omega,by omega⟩

end
end ACSP.Hurwitz.Hecke
