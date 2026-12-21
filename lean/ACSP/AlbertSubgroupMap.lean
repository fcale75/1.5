import ACSP.AlbertEncode
/-!
# The action of the plane commutes with extension of scalars

The first component transforms by conjugation. On the second one
the matrix acts on a column.
-/
namespace ACSP.Cayley.Composition.Subplane
open Matrix Double Module
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] ring
variable {F V K L X : Type} [Field F] [CharZero F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V]
    {M : Composition F V} [NontriviallyNormedField K] {σ : F →+* K}
    [Field L] [CharZero L] [NonAssocRing X] [Module L X] [StarRing X]
    [IsScalarTower L X X] [SMulCommClass L X X] [Nontrivial X]
    {N : Composition L X} {τ : F →+* L}
    {f : Extension M N τ} {P : Subplane M σ} (m : Models f P)
    {d : Fˣ} {c : Lˣ} (dc : τ d.val = c.val)
local notation "φ" => Pair.extendMap (toPair P) f
local notation "H" => gram (D := P.algebra) (d:F)
local notation "H'" => gram (D := P.extended f) (c:L)
variable (π : isometries (gram (D := P.algebra) (d:F)) →*
      isometries (gram (D := P.extended f) (c:L)))
    (entries : ∀ g i j, (π g).val.val i j = P.toPair.extendMap f (g.val.val i j))

include entries in
omit [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V]
    [IsScalarTower L X X] [SMulCommClass L X X] in
theorem act_extend (g : isometries H) (a : Mat P.algebra × Col P.algebra) :
    extend_parts f P (act g.val a) = act (π g).val (extend_parts f P a) := by
  have eq (g : isometries H) : (φ).mapMatrix g.val.val = (π g).val.val := by
    ext i j : 1
    exact (entries g i j).symm
  have inv : (φ).mapMatrix g.val.inv = (π g).val.inv := by
    have h := eq g⁻¹
    rw [map_inv] at h
    exact h
  apply Prod.ext
  · change (φ).mapMatrix (g.val.val * a.1 * g.val.inv) =
      (π g).val.val * (φ).mapMatrix a.1 * (π g).val.inv
    rw [map_mul,map_mul,eq,inv]
  funext i
  change φ ((g.val.val *ᵥ a.2) i) = ((π g).val.val *ᵥ (fun r => φ (a.2 r))) i
  simp only [mulVec,dotProduct,map_sum,map_mul,entries]

variable (S : ScalarStar F V) (Y : ScalarStar L X) [FiniteDimensional F V]
    (dim : finrank F V = finrank L X) (nd : M.Nondegenerate)
local notation "E" => Extension.mapSpace f S Y dc

include dc in
omit [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V]
    [IsScalarTower L X X] [SMulCommClass L X X] [FiniteDimensional F V] in
theorem Models.decode (p : space (weights d) S) :
    m.localModel.decode c (E p).val = extend_parts f P (m.rational.decode d p.val) := by
  have eq : (E p).val = m.localModel.encode c.val (extend_parts f P (m.rational.decode d p.val)) := by
    ext i j : 1
    rw [Extension.entry,← m.encode dc,m.rational.encode_decode p.property]
  rw [eq,m.localModel.decode_encode]

set_option maxHeartbeats 1600000 in
include entries in
theorem Models.subgroup_map (g : isometries H) :
    f.automorphism S Y dc dim nd (m.rational.subgroup P.toPair.model d S g) =
      m.localModel.subgroup (P.toPair.extend f).model c Y (π g) := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply f.matrix_ext S Y dc dim nd
  intro p
  change (f.automorphism S Y dc dim nd (m.rational.subgroup P.toPair.model d S g)).val (E p) =
    (m.localModel.subgroup (P.toPair.extend f).model c Y (π g)).val (E p)
  rw [Extension.automorphism_apply]
  apply Subtype.ext
  ext i j : 1
  rw [Extension.entry]
  change f.ι (m.rational.encode d.val (act g.val (m.rational.decode d p.val)) i j) =
    m.localModel.encode c.val (act (π g).val (m.localModel.decode c (E p).val)) i j
  rw [m.encode dc,m.decode dc S Y,act_extend π entries]

end
end ACSP.Cayley.Composition.Subplane
