/-
Copyright (c) 2026 William Hasley. All rights reserved.
Released under GNU GPL3 license as described in the file LICENSE.
Authors: William Hasley
-/

import QuantSem.StdLib.CoordinateSpace.CoordinateSpace
import QuantSem.StdLib.Constructions.QubitControl
import QuantSem.StdLib.Constructions.QubitData
import Mathlib.Data.Complex.Basic

open BasisCircuitList
open AbstractBasisRegister
open BasisState
open BasisGate
open ComplexSpaces
open CoordinateSpace
open QubitControl
open QubitData


@[reducible]
noncomputable def WireFamily (n : ℕ) : List BasisRegister := List.replicate (n + 1) QubitSpace

@[simp, defeq]
public theorem WireFamiltyAtZero : WireFamily 0 = [QubitSpace] := by rfl

@[simp]
public theorem WireFamilyInduction (k : ℕ) : WireFamily (k + 1) = (WireFamily k) ++ [QubitSpace]
  := by induction k with
    | zero => rfl
    | succ n ih => unfold WireFamily; unfold WireFamily at ih; unfold List.replicate; rw[ih]; rfl

@[simp]
public theorem WireFamilyLen (k : ℕ) : (WireFamily k).length = k + 1
  := by simp

@[simp]
public theorem WireFamilyGet (k : ℕ) (i : Fin (WireFamily k).length)
  : (WireFamily k).get i = QubitSpace := by simp

@[simp]
public theorem WireFamilyGetIndexing (k : ℕ) (i : Fin (WireFamily k).length)
  : ((WireFamily k).get i).indexing = Fin 2 := by simp

public noncomputable def hadamard' : BasisGateType (⨂ᵣ [QubitSpace]) (⨂ᵣ [QubitSpace]) := hadamard

open BasisCircuitOverList

instance {k : ℕ} : BEq ((WireFamily (k + 1)).get ⟨k + 1, (by simp)⟩).indexing where
  beq := fun a b => by simp at a; simp at b; apply a == b

noncomputable def QFT_submodule (n : ℕ) : BasisListCircuit :=
  InductiveCircuit WireFamily baseCase ind n where
  baseCase : BasisCircuitOverList (WireFamily 0) := Gate (hadamard')
  ind (k : ℕ) (c : BasisCircuitOverList (WireFamily k)) : BasisCircuitOverList (WireFamily (k + 1))
  :=    (HorizontalComp
          (BasisCircuitListCoe (WireFamilyInduction k).symm (VerticalComp c IdWire))
          (Gate (DirtyControlGate (WireFamily (k + 1)) (.mk (k + 1) (by simp)) (.mk 0 (by simp)) (fun b => by simp at b; apply if b == (1 : Fin 2) then rotation (k + 1) else (SyntacticGate.IdGate QubitSpace)))))
          -- typechecking helped with the indices!

noncomputable def QFT (n : ℕ) : BasisListCircuit :=
  InductiveCircuit WireFamily baseCase ind n where
  baseCase : BasisCircuitOverList (WireFamily 0) := Gate (hadamard')
  ind (k : ℕ) (c : BasisCircuitOverList (WireFamily k)) : BasisCircuitOverList (WireFamily (k + 1))
  :=
    HorizontalComp (QFT_submodule (k + 1)).circuit (VerticalComp IdWire c)
