/-
Copyright (c) 2026 William Hasley. All rights reserved.
Released under GNU GPL3 license as described in the file LICENSE.
Authors: William Hasley
-/


module


public import Mathlib.CategoryTheory.Pi.Monoidal
public import QuantSem.QuantumLib.Category.StrictQuantumCategory
public import QuantSem.QuantumLib.Category.QuantumCategory

namespace StrictQuantumCategoryTheory

open CategoryTheory

variable (C : Type u) [Category.{v, u} C] [StrictQuantumCategory C]

public abbrev QuantumRegister : Type u := C
public abbrev unitRegister : QuantumRegister C := MonoidalCategoryStruct.tensorUnit C

scoped infixr:90 " ⊗ᵣ " => StrictQuantumCategory.toMonoidalCategory.tensorObj

public def QuantumMulTensor (l : List (QuantumRegister C)) : QuantumRegister C := match l with
    | [] => StrictQuantumCategory.toMonoidalCategory.tensorUnit
    | [e] => e
    | h :: h' :: t => h ⊗ᵣ (QuantumMulTensor (h' :: t))


-- scoped notation "⨂ᵣ" l => StrictQuantumCategory.toMonoidalCategory.tensorObj (fun (i : Fin (List.length l)) => List.get l i)
scoped notation:90 "⨂ᵣ" l => QuantumMulTensor l


end StrictQuantumCategoryTheory



namespace QuantumCategoryTheory

open CategoryTheory

variable (C : Type u) [Category.{v, u} C] [QuantumCategory C]

public abbrev QuantumRegister : Type u := C
public abbrev unitRegister : QuantumRegister C := MonoidalCategoryStruct.tensorUnit C

public abbrev QuantumCoeffUnit : Scalars C := CategoryStruct.id (unitRegister C)

scoped infixr:90 " ⊗ᵣ " => QuantumCategory.toMonoidalCategory.tensorObj

public def QuantumMulTensor (l : List (QuantumRegister C)) : QuantumRegister C := match l with
    | [] => QuantumCategory.toMonoidalCategory.tensorUnit
    | [e] => e
    | h :: h' :: t => h ⊗ᵣ (QuantumMulTensor (h' :: t))

-- scoped notation "⨂ᵣ" l => QuantumCategory.toMonoidalCategory.tensorObj (fun (i : Fin (List.length l)) => List.get l i)
scoped notation:90 "⨂ᵣ" l => QuantumMulTensor l

end QuantumCategoryTheory
