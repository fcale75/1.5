import ACSP.FiniteModulo

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

theorem FiniteModulo.lift {Z B : Submodule k V} {f : V →ₗ[k] W}
    (h : FiniteModulo (Z.map f) (B.map f)) (sub : B ≤ Z) :
    FiniteModulo Z (B ⊔ (Z ⊓ LinearMap.ker f)) := by
  obtain ⟨S,fg,le⟩ := h
  obtain ⟨T,ft,tz,st⟩ := finite_lifts f Z S fg
  refine ⟨T,ft,fun z hz => ?_⟩
  obtain ⟨x,hx,_,⟨b,hb,rfl⟩,eq⟩ := Submodule.mem_sup.mp (le (Submodule.mem_map_of_mem hz))
  have eq' : f (z-b) = x := by rw [map_sub,← eq,add_sub_cancel_right]
  obtain ⟨t,ht,et⟩ := st ⟨hx,z-b,Z.sub_mem hz (sub hb),eq'⟩
  refine Submodule.mem_sup.mpr ⟨t,ht,z-t,Submodule.mem_sup.mpr
    ⟨b,hb,z-t-b,⟨Z.sub_mem (Z.sub_mem hz (tz ht)) (sub hb),?_⟩,
      add_sub_cancel _ _⟩,add_sub_cancel _ _⟩
  change f (z-t-b) = 0
  rw [sub_right_comm,map_sub,et,eq',sub_self]

theorem FiniteModulo.trans {Z B C : Submodule k V} (h : FiniteModulo Z B)
    (g : FiniteModulo B C) : FiniteModulo Z C := by
  obtain ⟨S,s,hs⟩ := h
  obtain ⟨T,t,ht⟩ := g
  exact ⟨S ⊔ T,s.sup t,by rw [sup_assoc]; exact hs.trans (sup_le_sup_left ht _)⟩

theorem FiniteModulo.of_sup {Z B C : Submodule k V} (h : FiniteModulo Z C)
    (sub : B ≤ C) : FiniteModulo (B ⊔ Z) C := by
  obtain ⟨S,s,hs⟩ := h
  exact ⟨S,s,sup_le (sub.trans le_sup_right) hs⟩

end
end ACSP.Polarization.Finiteness
