/-
Copyright (c) 2026 William Hasley. All rights reserved.
Released under GNU GPL3 license as described in the file LICENSE.
Authors: William Hasley
-/


module

public import QuantSem.QuantumLib.Category.StrictQuantumCategory
public import QuantSem.QuantumLib.Category.QuantumCategory
public import QuantSem.QuantumLib.Registers.Category
public import QuantSem.QuantumLib.States.Category

namespace StrictQuantumCategoryTheory

open CategoryTheory


variable (C : Type u) [Category.{v, u} C] [QC : StrictQuantumCategory C]

/-
    A Gate between two registers R1 and R2 is represented as a Morphism G : R1 ⟶ R2
-/

public abbrev QuantumGate (R1 R2 : QuantumRegister C) : Type v := R1 ⟶ R2


public def QuantumGateTensor {R1 R2 R3 R4 : QuantumRegister C}
  (G1 : QuantumGate C R1 R2) (G2 : QuantumGate C R3 R4) : QuantumGate C (R1 ⊗ᵣ R3) (R2 ⊗ᵣ R4)
  := QC.tensorHom G1 G2

scoped infixr:70 " ⊗ₕ " => QuantumGateTensor

public def ApplyGate {R1 R2 : QuantumRegister C} (S : QuantumState C R1) (G : QuantumGate C R1 R2)
  : QuantumState C R2 := S ≫ G

scoped infixr:60 " ▸ " => ApplyGate

end StrictQuantumCategoryTheory


namespace QuantumCategoryTheory

open CategoryTheory


variable (C : Type u) [Category.{v, u} C] [QC : QuantumCategory C]


/-
    A Gate between two registers R1 and R2 is represented as a Morphism G : R1 ⟶ R2
 -/

public abbrev QuantumGate (R1 R2 : QuantumRegister C) : Type v := R1 ⟶ R2


public def QuantumGateTensor {R1 R2 R3 R4 : QuantumRegister C}
  (G1 : QuantumGate C R1 R2) (G2 : QuantumGate C R3 R4) : QuantumGate C (R1 ⊗ᵣ R3) (R2 ⊗ᵣ R4)
  := QC.tensorHom G1 G2

scoped infixr:70 " ⊗ₕ " => QuantumGateTensor

public def ApplyGate {R1 R2 : QuantumRegister C} (S : QuantumState C R1) (G : QuantumGate C R1 R2)
  : QuantumState C R2 := S ≫ G

scoped infixr:60 " ▸ " => ApplyGate

/-
  In this setting, one can sum states
-/

public def QuantumGateSum {R1 R2 : QuantumRegister C} (G1 G2 : QuantumGate C R1 R2)
  : QuantumGate C R1 R2 := G1 + G2

scoped infixr:70 " +ₕ " => QuantumGateSum

end QuantumCategoryTheory
