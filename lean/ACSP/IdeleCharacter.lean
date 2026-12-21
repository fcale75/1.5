import ACSP.IdeleSquares
import ACSP.QuadraticSeparation
import ACSP.AuxiliaryPlaces

/-!
# A quadratic idele class character ramified at a prescribed place

Take a nonsquare unit at p, extended by one elsewhere. At finitely
many other places impose local square conditions detecting the global
classes with even valuations. The given idele survives modulo rational
elements, squares and the resulting open subgroup with the additional
square condition at p. A linear functional now gives the character.
-/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology TwoLines
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]

def TestsAway (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ p : HeightOneSpectrum (𝓞 F), ∃ S : Set (HeightOneSpectrum (𝓞 F)),
    S.Finite ∧ p ∉ S ∧ SquareTests localization S

theorem testsAway_of_dense {Ω : Type} [Field Ω] [Algebra F Ω] [IsGalois F Ω] [IsAlgClosed Ω]
    {frob : Pl → Gal(Ω/F)} {good : Set Pl} {prime : Pl → ℕ}
    (dense : DegreeOneDense frob good prime) (fix : SquareFrob frob good localization) :
    TestsAway F := by
  intro p
  obtain ⟨S,fin,sub,test⟩ := (dense.remove (Set.finite_singleton p)).tests (loc := localization)
    (fun v h => fix v h.1)
  exact ⟨S,fin,fun h => (sub h).2 rfl,test⟩

structure CharacterAt (z : Adˣ) where
  χ : Adˣ →* Multiplicative (ZMod 2)
  lc : IsLocallyConstant χ
  trivial : ∀ a : Fˣ, χ ((data F).δ a) = 1
  value : χ z = Multiplicative.ofAdd 1

theorem TestsAway.character (test : TestsAway F) (p : Pl) (z : Adˣ)
    (unit : z ∈ (integral F).units) (away : Supported p z)
    (ns : ¬ IsSquare (component p z)) : Nonempty (CharacterAt z) := by
  obtain ⟨S,fin,out,tests⟩ := test p
  let P := (powMonoidHom 2 : Adˣ →* Adˣ).range
  let U := testGroup (insert p S)
  let H := (data F).δ.range ⊔ (P ⊔ U)
  have openH : IsOpen (H : Set Adˣ) :=
    H.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset
      ((test_open (fin.insert p)).mem_nhds U.one_mem)
      (show U ≤ H from le_sup_of_le_right le_sup_right))
  have sq (x : Adˣ) : x^2 ∈ H := by
    have le : P ≤ H := le_sup_of_le_right le_sup_left
    exact le ⟨x,rfl⟩
  have good : z ∈ testGroup S := by
    refine ⟨unit,fun v hv => ?_⟩
    have h : component v z = 1 := Units.ext (away v (by rintro rfl; exact out hv))
    rw [h]
    exact IsSquare.one
  have bad : z ∉ H := by
    intro hz
    obtain ⟨_,⟨a,rfl⟩,u,hu,eq⟩ := Subgroup.mem_sup.mp hz
    have small : U ≤ testGroup S := fun _ h =>
      ⟨h.1,fun v hv => h.2 v (Set.mem_insert_of_mem _ hv)⟩
    have iu : u ∈ P ⊔ testGroup S := (sup_le_sup_left small P) hu
    have iz : z ∈ P ⊔ testGroup S := (show testGroup S ≤ P ⊔ testGroup S from le_sup_right) good
    have h : (data F).δ a ∈ P ⊔ testGroup S := by
      have e : (data F).δ a = z * u⁻¹ := by rw [← eq,mul_inv_cancel_right]
      rw [e]
      exact (P ⊔ testGroup S).mul_mem iz ((P ⊔ testGroup S).inv_mem iu)
    have sa := rational_square tests h
    obtain ⟨_,⟨w,rfl⟩,b,hb,rfl⟩ := Subgroup.mem_sup.mp hu
    apply ns
    rw [← eq,map_mul,map_mul]
    exact (sa.map ((component p).comp (data F).δ)).mul
      (((IsSquare.sq w).map (component p)).mul (hb.2 p (Set.mem_insert p S)))
  obtain ⟨χ,lc,van,val⟩ := quadratic_separation H openH sq bad
  exact ⟨⟨χ,lc,fun a => MonoidHom.mem_ker.mp
    (van ((show (data F).δ.range ≤ H from le_sup_left) ⟨a,rfl⟩)),val⟩⟩

end
end ACSP.FiniteIdeles
