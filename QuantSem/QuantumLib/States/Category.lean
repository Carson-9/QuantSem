/-
Copyright (c) 2026 William Hasley. All rights reserved.
Released under GNU GPL3 license as described in the file LICENSE.
Authors: William Hasley
-/


module

public import QuantSem.QuantumLib.Category.StrictQuantumCategory
public import QuantSem.QuantumLib.Category.QuantumCategory
public import QuantSem.QuantumLib.Registers.Category

namespace StrictQuantumCategoryTheory

open CategoryTheory


variable (C : Type u) [Category.{v, u} C] [QC : StrictQuantumCategory C]

/-
    A State over some register R is represented as a Morphism S : 𝟙 ⟶ R
 -/

public abbrev QuantumState (R : QuantumRegister C) : Type v := (unitRegister C) ⟶ R


public def QuantumStateTensor {R1 R2 : QuantumRegister C}
  (S1 : QuantumState C R1) (S2 : QuantumState C R2) : QuantumState C (R1 ⊗ᵣ R2)
  := (QC.leftUnitor (unitRegister C)).inv ≫ (QC.tensorHom S1 S2)

scoped infixr:70 " ⊗ₛ " => QuantumStateTensor

end StrictQuantumCategoryTheory


namespace QuantumCategoryTheory

open CategoryTheory


variable (C : Type u) [Category.{v, u} C] [QC : QuantumCategory C]

/-
    A State over some register R is represented as a Morphism S : 𝟙 ⟶ R
-/

public abbrev QuantumState (R : QuantumRegister C) : Type v := (unitRegister C) ⟶ R


public def QuantumStateTensor {R1 R2 : QuantumRegister C}
  (S1 : QuantumState C R1) (S2 : QuantumState C R2) : QuantumState C (R1 ⊗ᵣ R2)
  := (QC.leftUnitor (unitRegister C)).inv ≫ (QC.tensorHom S1 S2)

scoped infixr:70 " ⊗ₛ " => QuantumStateTensor

/-
  In this setting, one can sum states
-/

public def QuantumStateSum {R : QuantumRegister C} (S1 S2 : QuantumState C R)
  : QuantumState C R := S1 + S2

scoped infixr:70 " +ₛ " => QuantumStateSum

/-
  An effect is defined as the adjoint of a state
-/

public def QuantumEffect (R : QuantumRegister C) : Type v := R ⟶ (unitRegister C)
public def QuantumEffectFromState {R : QuantumRegister C} (S : QuantumState C R)
  : QuantumEffect C R := S†

/-
  Effects have a natural action on states, as they represent a "measurement"
-/

public def QuantumMeasure {R : QuantumRegister C} (S : QuantumState C R) (E : QuantumEffect C R)
  : Scalars C := S ≫ E

scoped notation "⟨" E " | " S "⟩" => QuantumMeasure S (QuantumEffectFromState E)

end QuantumCategoryTheory
