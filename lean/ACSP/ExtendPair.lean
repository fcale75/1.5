import ACSP.DoubleBasis

/-! # Extension of the pair and the line perpendicular to its algebra -/
namespace ACSP.Cayley.Composition.Pair
open QuaternionAlgebra
open scoped Quaternion
noncomputable section

variable {F O K A : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O]
    [StarRing O] [Nontrivial O] [IsScalarTower F O O] [SMulCommClass F O O]
    [Field K] [CharZero K] [NonAssocRing A] [Module K A] [StarRing A] [Nontrivial A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    {C : Composition F O} {N : Composition K A} {σ : F →+* K}
    (P : C.Pair) (e : Extension C N σ)
local notation "Q" => ℍ[F,P.a,P.b]

def extend : N.Pair where
  i := e.ι P.i
  j := e.ι P.j
  pure_i := by rw [← e.conj,P.pure_i,map_neg]
  pure_j := by rw [← e.conj,P.pure_j,map_neg]
  anti := by rw [← e.mul,← e.mul,P.anti,map_neg]

omit [CharZero F] [Nontrivial O] [IsScalarTower F O O] [SMulCommClass F O O]
  [CharZero K] [IsScalarTower K A A] [SMulCommClass K A A] in
theorem extend_fst : (P.extend e).a = σ P.a := by
  change -N.norm (e.ι P.i) = σ (-C.norm P.i)
  rw [map_neg,e.norm]

omit [CharZero F] [Nontrivial O] [IsScalarTower F O O] [SMulCommClass F O O]
  [CharZero K] [IsScalarTower K A A] [SMulCommClass K A A] in
theorem extend_snd : (P.extend e).b = σ P.b := by
  change -N.norm (e.ι P.j) = σ (-C.norm P.j)
  rw [map_neg,e.norm]

def extendMap : Q →+* ℍ[K,(P.extend e).a,(P.extend e).b] where
  toFun x := ⟨σ x.re,σ x.imI,σ x.imJ,σ x.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [P.extend_fst,P.extend_snd]
  map_add' x y := by ext <;> simp

omit [Nontrivial O] [IsScalarTower F O O] [SMulCommClass F O O]
    [IsScalarTower K A A] [SMulCommClass K A A] in
theorem extended_entry (x : Q) : (P.extend e).map (P.extendMap e x) = e.ι (P.map x) := by
  change σ x.re • (1 : A) + σ x.imI • e.ι P.i + σ x.imJ • e.ι P.j +
    σ x.imK • (e.ι P.i * e.ι P.j) =
    e.ι (x.re • (1 : O) + x.imI • P.i + x.imJ • P.j + x.imK • (P.i * P.j))
  simp only [map_add,map_smulₛₗ,e.one,e.mul]

theorem extend_normal {z : O} (hz : z ∈ P.pairing.ker) :
    e.ι z ∈ (P.extend e).pairing.ker := by
  let m := (P.extend e).pairing (e.ι z)
  have h (x : Q) : m (P.extendMap e x) = 0 := by
    change N.re (e.ι z * (P.extend e).map (P.extendMap e x)) = 0
    rw [P.extended_entry,← e.mul,← e.real,P.zero_pair hz,map_zero]
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro x
  change m x = 0
  have eq : x = x.re • P.extendMap e 1 + x.imI • P.extendMap e ⟨0,1,0,0⟩ +
      x.imJ • P.extendMap e ⟨0,0,1,0⟩ + x.imK • P.extendMap e ⟨0,0,0,1⟩ := by
    ext <;> simp [extendMap]
  rw [eq]
  simp only [map_add,map_smul,h,smul_zero,add_zero]

theorem compatible_doubling [FiniteDimensional F O] [FiniteDimensional K A]
    (dim : Module.finrank F O = 8) (local_dim : Module.finrank K A = 8)
    (nd : C.Nondegenerate) (ha : P.a ≠ 0) (hb : P.b ≠ 0) :
    ∃ (W : Double.Coordinates F Q O)
      (Z : Double.Coordinates K ℍ[K,(P.extend e).a,(P.extend e).b] A),
      W.incl = P.map ∧ Z.incl = (P.extend e).map ∧ Z.c = σ W.c ∧
      ∀ x, Z.pair (e.ι x) = (P.extendMap e (W.pair x).1,P.extendMap e (W.pair x).2) := by
  obtain ⟨z,hz,nz⟩ := P.exists_normal dim nd ha hb
  have nz' : N.norm (e.ι z) ≠ 0 := by
    rw [← e.norm]
    exact (map_ne_zero_iff σ σ.injective).mpr nz
  have a : (P.extend e).a ≠ 0 := by rw [P.extend_fst]; exact (map_ne_zero_iff σ σ.injective).mpr ha
  have b : (P.extend e).b ≠ 0 := by rw [P.extend_snd]; exact (map_ne_zero_iff σ σ.injective).mpr hb
  obtain ⟨W,i,c,w⟩ := P.doubling_at dim ha hb hz nz
  obtain ⟨Z,j,k,v⟩ := (P.extend e).doubling_at local_dim a b (P.extend_normal e hz) nz'
  refine ⟨W,Z,i,j,by rw [k,c,map_neg,e.norm],?_⟩
  intro x
  apply Z.pair.symm.injective
  rw [Z.pair.symm_apply_apply,v,P.extended_entry,P.extended_entry,← e.mul,← map_add,← w]
  simp

end
end ACSP.Cayley.Composition.Pair
