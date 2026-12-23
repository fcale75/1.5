import ACSP.DominantGroupFinite
import ACSP.SnapperCutImage

/-! # A missing generic point lowers the degree of the Euler polynomial -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order MonObj
open Inversion.ProjectivePair Cech Cech.LocalFrameMap PicardSystem
noncomputable section
set_option maxHeartbeats 2400000
open scoped ENat
variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "o" => IsLocalRing.closedPoint k
variable {A : Type} [AddCommGroup A] (P : PicardSystem X.left A)
attribute [local instance] PicardProducts.c PicardProducts.a

open FiniteDegree
variable [CharP k 2]

theorem small_image_difference (S : PicardProducts X) (a : A) (amp : ample (P.rep a))
    (f : X ⟶ X) [IsMonHom f] (nf : ¬ IsFinite f.left) :
    ∃ m : ℕ, 0 < m ∧ ∀ b : A, (fwdDiff (1:ℕ))^[numericalDimension X]
      (fun n => Euler.chi P (n • m • P.pullClass P f.left a + b)) = 0 := by
  classical
  obtain ⟨m,pos,h⟩ := avoids_multiple P S a amp
  have := proper_map f
  obtain ⟨l,len,c,cov⟩ := cut_proper h (Set.range f.left)
    (f.left.isClosedMap.isClosed_range) (mt (finite_at_generic f) nf)
  let z := m • P.pullClass P f.left a
  have e (i : {U // U ∈ l}) : cuts P z (f.left ⁻¹' (i.val : Set X.left)) := by
    have w := (c i.val i.property).pull P f.left
    rw [map_nsmul] at w
    exact w
  choose s hs using e
  let L := l.attach.map s
  have sz : L.length = numericalDimension X := by simp [L,len]
  refine ⟨m,pos,fun b => ?_⟩
  have bd (t : A) := bounded_of_finite (Finiteness.line_finite X amp) (P.line t)
  have eq := difference_of_sections (fun n => P.rep (n • z + b))
    (fun s n => multiply (twist_pair P z b n) s)
    (fun i j n => exchange _ _ (P.line z) i j) X.hom (numericalDimension X)
    (fun n => bd _) L
  rw [sz] at eq
  apply eq
  intro x
  obtain ⟨U,mem,hx⟩ := cov (f.left x) ⟨x,rfl⟩
  let i : {U // U ∈ l} := ⟨U,mem⟩
  have good : x ∈ locus _ (s i) := by rw [hs]; exact hx
  obtain ⟨V,_,hv,fr⟩ := good
  have frame : FrameOn (P.rep z) V (LocalFrameMap.res _ le_top (s i)) := by
    intro W hw
    rw [LineAtlas.restrict_twice]
    exact fr W hw
  exact ⟨s i,List.mem_map.mpr ⟨i,List.mem_attach _ _,rfl⟩,V,hv,fun _ h _ =>
    multiply_near _ (s i) frame h⟩

end
end ACSP.Polarization.Snapper
