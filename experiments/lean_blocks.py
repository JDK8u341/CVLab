"""Render blockwise Lean kernel proofs for a finite Boolean check."""

from spatial_endpoint_two_step_certificate import grouped_cases


def verify_blocks(name: str, check: str, count: int, size: int) -> None:
    blocks = (count + size - 1) // size
    for block in range(blocks):
        start = block * size
        width = min(size, count - start)
        print(f"""private theorem {name}{block} : ∀ i : Fin {width},
    {check} ⟨{start} + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel
""")
    print(f"""private theorem {name} (state : Fin {count}) : {check} state = true := by
  refine endpoint_verify_blocks (blockSize := {size}) (by decide) {check} ?_ state
  intro ⟨b, bounded⟩""")
    print("\n".join(grouped_cases("b", blocks)))
    for block in range(blocks):
        print("  · intro offset inside")
        if (block + 1) * size > count:
            print(f"    change {size * block} + offset.val < {count} at inside")
        print(f"    exact {name}{block} ⟨offset.val, by omega⟩")
    print()
