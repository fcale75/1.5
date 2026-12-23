import ACSP.SnapperDirectSum
import Mathlib.Topology.Sheaves.MayerVietoris

namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open Inversion.ProjectivePair Cech Cech.LocalFrameMap
noncomputable section
set_option maxHeartbeats 2200000

open CategoryTheory.Abelian CategoryTheory.Limits
universe w v
variable {C : Type w} [Category.{v} C] [Abelian C] [HasExt.{1} C]

theorem vanish_three (S : ShortComplex C) (ex : S.ShortExact) (F : C) (n : ℕ)
    (a : Subsingleton (Ext.{1} S.X₁ F n)) (b : Subsingleton (Ext.{1} S.X₂ F (n+1))) :
    Subsingleton (Ext.{1} S.X₃ F (n+1)) := by
  have z (x : Ext.{1} S.X₃ F (n+1)) : x = 0 := by
    obtain ⟨y,rfl⟩ := Ext.contravariant_sequence_exact₃ ex F x (b.elim _ _) (Nat.add_comm 1 n)
    rw [a.elim y 0,Ext.comp_zero]
  exact ⟨fun x y => (z x).trans (z y).symm⟩

theorem vanish_pair (A B F : C) (n : ℕ)
    (a : Subsingleton (Ext.{1} A F n)) (b : Subsingleton (Ext.{1} B F n)) :
    Subsingleton (Ext.{1} (A ⊞ B) F n) := by
  exact Ext.biprodAddEquiv.injective.subsingleton

end
end ACSP.Polarization.Snapper
