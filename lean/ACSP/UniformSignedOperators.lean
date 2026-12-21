import ACSP.SignedNeighborSum

/-! # Matching both signs simultaneously on a finite list of vectors -/
namespace ACSP.ClassSet
open DoubleCoset Module Hecke Matrix Picard
noncomputable section
variable {k I A T G : Type} [Field k] [CharP k 2] [Group A] [Group T] [Group G]
    {e : T →* A} {i : G →* T} {u : T} {Γ U : Subgroup A} {ε : A → Bool}
    {n : ℕ}
namespace OddShift

variable {R K L Q W J : Type} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [AddCommGroup L] [Module R L] [Group W]
    [Finite I] {σ : R →+* k} {π : L →ₛₗ[σ] A → k} {S : Q → Finset A}
    (D : Systems σ (algebraMap R K) π (fun q => neighbors k (S q)) I W)
    {sign : Q → Bool} (basis : I → L) [DecidableEq I]
    (dual : ∀ a b, D.coord a (basis b) = if a = b then 1 else 0)
    (primes : AllPrecisions D sign)
    (support : ∀ q d, d ∈ S q → Allowed e i u ε (sign q) d)

include dual primes in
omit [CharP k 2] in
theorem simultaneous [Finite J] (v : J → L) (q : Q) :
    ∃ q', sign q' = !(sign q) ∧
      ∀ j, neighbors k (S q') (π (v j)) = neighbors k (S q) (π (v j)) := by
  classical
  let _ := Fintype.ofFinite J
  choose d nd close using fun j => sufficient_precision D (v j) basis dual
  let m := ∏ j, d j
  have nz : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => nd j
  obtain ⟨F,N,_,_,_,_,⟨data⟩⟩ := primes m nz
  obtain ⟨q',flip,matchAt⟩ := match_prime D data q
  refine ⟨q',flip,fun j => close j q q' ?_⟩
  intro l
  obtain ⟨a,za,diff⟩ := matchAt l
  have dvd : d j ∣ m := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  obtain ⟨b,hb⟩ := dvd
  exact ⟨b*a,by rw [map_mul,za,mul_zero],by rw [diff,hb,mul_assoc]⟩

include dual primes support in
omit [CharP k 2] in
theorem either_sign [Finite J] (v : J → L) (q : Q) (s : Bool) :
    SumAt e i u ε s (fun j => π (v j)) (fun j => π (D.T q (v j))) := by
  by_cases eq : s = sign q
  · subst s
    exact ⟨S q,support q,fun j => (D.reduce q (v j)).symm⟩
  obtain ⟨q',flip,agree⟩ := simultaneous D basis dual primes v q
  have h : sign q' = s := flip.trans (by revert eq; cases s <;> cases sign q <;> decide)
  exact ⟨S q',h ▸ support q',fun j => (agree j).trans (D.reduce q (v j)).symm⟩

end OddShift
end
end ACSP.ClassSet
