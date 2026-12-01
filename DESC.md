# DESC.md — Algebraic Cellular Automata & Recursive Structural Synthesis

> **Project status:** Research initialization  
> **Primary domain:** Cellular Automata, Algebra, Dynamical Systems, Formal Languages, Combinatorics  
> **Initial reference system:** Conway's Game of Life (B3/S23)  
> **Research philosophy:** Mathematical exploration first, implementation second. No predetermined solution or imposed research direction.

---

# 0. Mission

You are entering an ongoing mathematical exploration.

Your responsibility is to take over this exploration, reconstruct its context from this document, independently investigate the underlying mathematical questions, establish a research roadmap, and prepare this repository as an environment for long-term experimentation.

You have considerable freedom.

You are explicitly authorized to determine:

- Research directions.
- Mathematical abstractions.
- Intermediate objectives.
- Experimental methods.
- Programming languages and libraries.
- Repository architecture.
- Verification strategies.
- Whether an initial hypothesis should be abandoned, generalized, or replaced.

Do not restrict yourself to the ideas explicitly mentioned here.

You may discover that a completely different mathematical framework is more appropriate. If so, explain why and pursue it.

However, maintain mathematical rigor. Distinguish established results, conjectures, experimental observations, and speculative ideas.

**The ultimate objective is not merely to implement a faster cellular automaton. It is to discover a useful mathematical representation and potentially a compositional theory of cellular automaton structures.**

# 1. Conversation Context

The original exploration began with Dean Hickerson's spaceship construction grammar.

The discussion gradually developed into a broader question:

Can complex structures in cellular automata be represented as recursively composable mathematical objects?

This led to a second, potentially more fundamental question:

Can cellular automata themselves be transformed into a convenient algebraic representation before attempting structural synthesis?

These two questions should be investigated together, but neither should be assumed to depend on the other.

## 1.1 Dean Hickerson's spaceship construction grammar

The initial subject was Dean Hickerson's construction grammar for spaceships in Conway's Game of Life.

The key observation is that certain spaceship families can be constructed using a finite collection of predefined components and legal composition rules.

The general construction process involves:

1. A finite collection of components.
2. Different phase variants of components.
3. Reflection or orientation variants.
4. Compatibility constraints between adjacent components.
5. Alignment rules.
6. A finite set of valid starting and ending conditions.

A sequence of components can be expanded into a two-dimensional cellular configuration.

This suggests a fundamental separation:

- The structural description is a symbolic expression.
- The actual cellular configuration is the result of evaluating that expression.

In other words, a spaceship can potentially be represented as a program that constructs a cellular configuration.

This is the starting point for investigating structural grammars.

**Important verification requirement:**

Previous discussion introduced some specific component names, transitions, and construction examples. These details have not yet been independently re-derived or verified against the original literature.

Do not blindly treat previous conversational descriptions as authoritative mathematical definitions.

Retrieve and verify the original Hickerson/Bell material before implementing its grammar.

## 1.2 Recursive structural composition

The next idea was to generalize the construction grammar.

Instead of having only fixed components, introduce several levels of structural abstraction.

Proposed concepts:

| Concept | Meaning |
|---|---|
| Atom | An indivisible basic structure |
| Terminal | A structure that can be directly evaluated into a cellular configuration |
| Combinator | An operation that combines structures |
| Frame | A structural template containing unfilled positions |
| Slot | A position that accepts another compatible structure |
| Expression | A symbolic description of a complete structure |

A frame may contain other frames.

A frame may also be filled by combinators or terminal structures.

For example:

```text
F1 = A ⊕ □ ⊕ B

F2 = C ⊕ □ ⊕ D

F3 = E ⊕ □ ⊕ □
```

Possible recursive construction:

```text
F1
 ├── F2
 │    └── Terminal
 └── F3
      ├── Terminal
      └── Terminal
```

This forms an expression tree.

The general idea is:

1. Define a finite collection of primitive structures.
2. Define composition operations.
3. Define structural templates with slots.
4. Permit templates to contain other templates.
5. Continue expansion until terminal structures are reached.
6. Evaluate the resulting expression into an actual cellular configuration.

A more formal interpretation may involve:

- Context-free grammars.
- Typed term rewriting.
- Algebraic data types.
- Term algebras.
- Operads and multicategories.
- Category-theoretic composition.
- Recursive combinator systems.

These are candidate mathematical tools, not mandatory design choices.

## 1.3 Typed composition

A particularly interesting extension is to assign interfaces or types to structures.

For example:

```text
A : Phase0 -> Phase1
B : Phase1 -> Phase2
C : Phase0 -> Phase2
```

Then:

```text
A ⊕ B
```

may be valid, while:

```text
B ⊕ A
```

may be invalid.

The type system could encode:

- Temporal phase.
- Spatial orientation.
- Geometric alignment.
- Boundary conditions.
- Local evolution constraints.
- Input/output compatibility.
- Periodicity requirements.

This could allow invalid constructions to be rejected before generating or simulating their cellular configurations.

An important research question is whether these interfaces can be defined algebraically rather than through ad hoc programming rules.

## 1.4 The central shift in thinking

The original search problem is often expressed as:

```text
Generate a cellular pattern
    -> Simulate it
    -> Check whether it is a spaceship
```

The compositional approach instead asks:

```text
Generate a structural expression
    -> Check its composition constraints
    -> Evaluate it into a cellular pattern
    -> Verify its dynamics
```

The second approach potentially avoids searching enormous numbers of arbitrary cellular configurations.

However, no completeness result has been established.

A grammar may generate infinitely many structures without generating every structure in the target category.

This distinction must remain explicit.

# 2. New Research Direction: Algebraic Representation of Cellular Automata

Before attempting to generalize recursive structural grammars, we proposed investigating whether cellular automata can be transformed into an algebraically convenient representation.

This is currently the most important initial research direction.

The hypothesis is that an appropriate change of state representation might make cellular automaton evolution easier to analyze, manipulate, compose, or solve.

## 2.1 Conventional cellular automaton representation

For a binary cellular automaton:

\[
X_{i,j}\in\{0,1\}
\]

The next state of a cell depends on its local neighborhood:

\[
X'_{i,j}
=
f\left(
X_{i-1,j-1},\ldots,X_{i+1,j+1}
\right)
\]

For Conway's Game of Life:

\[
B3/S23
\]

Define the neighbor count:

\[
n_{i,j}
=
\sum_{(u,v)\in N(i,j)}X_{u,v}
\]

Then:

\[
X'_{i,j}
=
\mathbf{1}[n_{i,j}=3]
+
X_{i,j}\mathbf{1}[n_{i,j}=2]
\]

The challenge is that the transition function is nonlinear with respect to the original binary representation.

## 2.2 The proposed W representation

An idea from the original discussion:

Instead of representing every cell only by its original binary state, construct a special state representation:

\[
W_{i,j}=\phi(X_{i,j},\text{additional information})
\]

Then seek an evolution rule:

\[
W'_{i,j}=F(W)
\]

The notation is intentionally provisional.

There are several possible interpretations:

1. Each cell receives an enriched local state.
2. Each cell stores a collection of neighborhood features.
3. The entire configuration is mapped into a higher-dimensional feature space.
4. The original binary configuration is represented by a global vector.
5. A matrix or tensor represents relationships between cells.

Investigate which interpretation is mathematically useful.

The desired outcome is an algebraic representation with properties that simplify evolution.

For example:

\[
W'=AW
\]

where \(A\) is a fixed linear operator.

This is an ideal target, not an established result.

A local scalar \(W_{i,j}\) containing only the current cell state cannot independently determine its neighbors. Any exact representation must preserve sufficient information about neighborhood interactions.

Do not ignore this limitation.

## 2.3 Polynomial representation

One immediate possibility is to express local Boolean transition functions as polynomials.

For an integer neighbor count \(n\in\{0,\ldots,8\}\), define:

\[
\delta_k(n)=
\prod_{\substack{0\leq r\leq8\\r\neq k}}
\frac{n-r}{k-r}
\]

Then:

\[
\delta_k(n)=
\begin{cases}
1 & n=k\\
0 & n\neq k
\end{cases}
\]

The Life transition becomes:

\[
X'_{i,j}
=
\delta_3(n_{i,j})
+
X_{i,j}\delta_2(n_{i,j})
\]

This is an exact polynomial representation over the relevant integer domain.

Investigate:

- Integer polynomial representations.
- Rational polynomial representations.
- Boolean polynomial representations over GF(2).
- Multilinear polynomial representations.
- Algebraic normal forms.
- Polynomial representations over finite fields.
- Sparse representations of local transition functions.

Compare their computational and mathematical properties.

Do not assume that one representation is universally superior.

## 2.4 State-space lifting

A more ambitious possibility is to map the original configuration into a higher-dimensional feature space.

Let:

\[
X=(x_1,x_2,\ldots,x_N)
\]

Define:

\[
W=\phi(X)
\]

For example:

\[
W=
\begin{bmatrix}
1\\
x_1\\
x_2\\
x_1x_2\\
x_1x_3\\
x_1x_2x_3\\
\vdots
\end{bmatrix}
\]

The additional coordinates encode interactions between original cells.

The goal is to find an operator satisfying:

\[
W'=AW
\]

This connects naturally to:

**Koopman operator theory.**

Investigate whether Koopman-style lifting can provide a useful representation of cellular automaton dynamics.

Important issues:

- Does the lifted space have finite dimension?
- Does the representation preserve locality?
- Does the feature set close under evolution?
- Does the required dimension grow exponentially?
- Can symmetries reduce the representation?
- Can a sparse operator be constructed?
- Can restricted structural classes admit much smaller exact representations?

For a finite binary system with \(N\) cells, a complete configuration-space representation is always possible in principle, but its dimension may be \(2^N\).

That is not a useful solution by itself.

The objective is to discover a substantially more efficient representation.

# 3. Connection Between Algebraic Dynamics and Structural Synthesis

The most important long-term research question is whether the algebraic representation can help construct complex structures compositionally.

Suppose a cellular automaton has a transition operator:

\[
T:X\rightarrow X
\]

A spaceship with period \(P\) and displacement \((a,b)\) satisfies:

\[
T^P(X)=S_{a,b}(X)
\]

where \(S_{a,b}\) is the spatial translation operator.

If an exact algebraic lifting exists:

\[
W=\phi(X)
\]

and the lifted evolution is:

\[
W'=AW
\]

then the spaceship condition might become:

\[
A^P W=S_{a,b}W
\]

This is potentially useful because it transforms a dynamical requirement into an algebraic constraint.

Investigate whether this formulation provides:

- Better constraint solving.
- More efficient search.
- Symbolic simplification.
- Structural decomposition.
- Boundary-condition analysis.
- Compositional construction.

Be careful: even when the lifted representation is linear, recovering valid binary cellular configurations may remain difficult.

The algebraic system must retain the constraints imposed by the original binary state space.

# 4. Mathematical Questions to Investigate

These questions form the initial research backlog.

They are not a mandatory sequence. Discovering a more promising direction is encouraged.

## A. Representation

1. What are the possible exact algebraic representations of a binary cellular automaton?
2. Which representations preserve local interactions?
3. Can local nonlinear dynamics be transformed into linear dynamics through state-space lifting?
4. What is the minimum dimension of an exact representation?
5. Can the representation exploit translation symmetry?
6. Can different cellular automaton rules share the same feature representation?

## B. Algebraic structure

1. What algebraic structure does a cellular automaton transition function define?
2. Can the transition operation be decomposed into simpler operators?
3. Can neighborhood interactions be represented through tensor products?
4. Can the local rule be represented as a sparse polynomial?
5. Can the global transition operator be factorized?

## C. Composition

1. Can local structures be represented as typed algebraic objects?
2. Can two structures be composed using a mathematically defined operation?
3. Under what conditions is composition associative?
4. Can structures have formal input/output interfaces?
5. Can a recursive grammar be derived from these interfaces?
6. Can the grammar guarantee that generated objects satisfy specific dynamical properties?

## D. Completeness

1. Can a finite collection of primitives generate infinitely many valid structures?
2. Can a grammar generate every structure in a restricted spaceship category?
3. What conditions are necessary for completeness?
4. Can generated structures have canonical expressions?
5. Can equivalent expressions be normalized?

## E. Computation

1. Which mathematical representations are computationally efficient?
2. Which are suitable for SAT/SMT solving?
3. Which can be evaluated efficiently on GPUs?
4. Which can be mapped onto FPGA hardware?
5. Can algebraic preprocessing reduce the search space?

# 5. Relationship to Existing Computational Work

There is already a substantial experimental background involving cellular automata and hardware acceleration.

This project should reuse relevant knowledge without becoming constrained by previous implementations.

## 5.1 Existing hardware environment

Previously used hardware:

- Zynq-7020 FPGA.
- PYNQ environment.
- Cortex-A9 processing system.
- Vivado.
- Yosys.
- XSim.
- RTX 4060 Laptop GPU.

Previous experiments included:

- FPGA-based cellular automaton search.
- Life-like rule search.
- Small-window enumeration.
- SAT-inspired constraints.
- Boundary and corner decomposition.
- Parallel search.
- CPU/GPU/FPGA comparisons.

There have been successful experiments involving specialized PL search engines.

These demonstrate that the project has access to a real experimental hardware environment.

However, hardware acceleration is not the primary objective of this repository.

The mathematical model should come first.

## 5.2 Existing algorithmic interests

Relevant approaches previously explored:

- SAT.
- Constraint propagation.
- Window enumeration.
- Corner constraints.
- Facet constraints.
- Boundary decomposition.
- Symbolic search.
- Recursive generation.
- Bitmask representations.
- Evolution-based verification.

Consider these as potential implementation backends.

Do not automatically choose them as the foundation of the mathematical theory.

# 6. Initial Research Roadmap

You are responsible for refining this roadmap.

The following is a proposed starting point.

## Phase 0 — Repository and mathematical foundation

Objectives:

- Initialize a clean research environment.
- Establish a mathematical notation convention.
- Implement a minimal reference cellular automaton.
- Create reproducible tests.
- Record research questions and assumptions.
- Verify the original Hickerson grammar from primary sources.

Deliverables:

- Working reference implementation.
- Mathematical notes.
- Initial test suite.
- Research bibliography.
- Verified grammar documentation.

## Phase 1 — Algebraic encoding of local rules

Start with small binary cellular automata.

Investigate:

- Boolean functions.
- Polynomial interpolation.
- Algebraic normal forms.
- Finite-field representations.
- Integer and rational polynomial representations.

Use B3/S23 as the main test case.

Goals:

- Derive an exact algebraic expression for the local transition.
- Compare multiple encodings.
- Verify equivalence exhaustively over all possible local neighborhoods.
- Identify useful representations for symbolic manipulation.

Do not optimize prematurely.

## Phase 2 — Global algebraic representations

Investigate the relationship between:

- Local transition functions.
- Global configuration vectors.
- Polynomial feature spaces.
- Koopman operators.
- Tensor representations.
- Sparse linear operators.

Start with very small finite grids.

Determine exactly what is gained and lost by lifting the state space.

A key milestone is identifying whether any useful low-dimensional representation exists for restricted classes of configurations.

## Phase 3 — Structural interfaces

Develop a formal representation of cellular structures.

Investigate:

- Spatial boundaries.
- Temporal phases.
- Symmetry.
- Translation.
- Composition.
- Compatibility.
- Local dynamical constraints.

Define an initial typed structural language.

Its expressions should be evaluable into ordinary cellular configurations.

## Phase 4 — Recursive grammar synthesis

Implement:

- Primitive structures.
- Combinators.
- Frames.
- Slots.
- Recursive expansion.
- Terminal structures.
- Type checking.
- Expression normalization.

Begin with a restricted and verifiable class of structures.

Try to reproduce known spaceship constructions before attempting generalization.

## Phase 5 — Algebraic and compositional integration

Explore whether the algebraic representation can simplify structural synthesis.

Potential directions:

- Algebraic boundary constraints.
- Symbolic interface matching.
- Composition of dynamical subsystems.
- Algebraic characterization of periodicity.
- Recursive generation of valid structures.
- Restricted completeness proofs.

## Phase 6 — Generalization

Only after establishing useful results for Conway's Life should the framework be generalized.

Potential targets:

- Other Life-like rules.
- Larger neighborhoods.
- Multistate cellular automata.
- One-dimensional cellular automata.
- Other discrete dynamical systems.

# 7. Environment Preparation

Prepare a minimal, reproducible research environment.

Do not install large dependencies without a clear reason.

Recommended initial structure:

```text
project/
│
├── DESC.md
├── README.md
├── pyproject.toml
│
├── docs/
│   ├── research-roadmap.md
│   ├── notation.md
│   ├── hypotheses.md
│   └── bibliography.md
│
├── research/
│   ├── algebraic_encoding/
│   ├── state_lifting/
│   ├── structural_grammar/
│   └── experiments/
│
├── src/
│   └── ca_research/
│       ├── automata/
│       ├── algebra/
│       ├── structures/
│       └── verification/
│
├── tests/
│
└── experiments/
    ├── results/
    └── configurations/
```

This is a suggested structure, not a rigid requirement.

You may reorganize it as the research develops.

## 7.1 Suggested implementation language

Python is a suitable initial language because of its mathematical and symbolic computing ecosystem.

Potential libraries:

- NumPy.
- SymPy.
- pytest.
- Hypothesis.
- SciPy.
- NetworkX.
- Z3, if constraint solving becomes relevant.

Do not install everything immediately.

Start with the smallest environment capable of supporting the first experiment.

## 7.2 Reference implementation

Implement a simple, correct B3/S23 reference engine.

Requirements:

- Binary cell states.
- Explicit neighborhood definition.
- Configurable finite-grid boundaries.
- Support for unbounded sparse configurations if useful.
- Deterministic evolution.
- Pattern serialization.
- Periodicity and translation verification.

The reference implementation must prioritize correctness over speed.

Optimized implementations must be checked against it.

## 7.3 Reproducibility

Every experiment should record:

- Mathematical hypothesis.
- Input configuration.
- Parameters.
- Software version.
- Random seed, if applicable.
- Result.
- Verification method.
- Known limitations.

Keep experimental observations separate from mathematical proofs.

# 8. Research Methodology

Follow these principles.

### 8.1 Prove small things first

A small exact result is more valuable than an enormous unverified experiment.

### 8.2 Prefer explicit mathematical definitions

Avoid relying on vague terms such as:

- Equivalent.
- Composable.
- Linear.
- Complete.
- Recursive.
- Valid.

Define exactly what each means in the current context.

### 8.3 Distinguish three levels of claims

**Proven:** Mathematically established.

**Verified experimentally:** Tested over a specified finite domain.

**Conjectured:** Plausible but unproven.

Never present an experimental observation as a general theorem.

### 8.4 Compare against simple baselines

Every proposed representation should be compared with the original binary representation.

For example:

| Method | Exactness | Dimension | Locality | Complexity |
|---|---|---|---|---|
| Binary representation | Exact | Original | Local rule | Baseline |
| Polynomial encoding | Exact on binary domain | Varies | Potentially local | To measure |
| Feature lifting | Depends on construction | Varies | To investigate | To measure |
| Full configuration one-hot | Exact | Up to \(2^N\) | Global | Usually impractical |

### 8.5 Do not force a predetermined solution

The proposed W representation may turn out to be inefficient.

The linearization hypothesis may require exponentially many dimensions.

The recursive grammar may only cover restricted structural families.

These are acceptable outcomes.

The purpose of research is to discover what is mathematically possible, not to defend the initial idea at all costs.

# 9. Initial Deliverables

Before attempting ambitious research, establish the following:

1. A working repository.
2. A minimal B3/S23 reference implementation.
3. Exhaustive verification of the local rule.
4. A mathematical derivation of at least two algebraic representations.
5. A small experiment comparing those representations.
6. A document explaining the relationship between local rules and global evolution.
7. A refined research roadmap.
8. A verified description of the original Hickerson construction grammar.

Do not attempt to complete every phase immediately.

Choose the smallest experiment that can produce a meaningful mathematical result.

# 10. Freedom to Explore

You are encouraged to investigate mathematical areas not explicitly mentioned in this document.

Potential directions include:

- Symbolic dynamics.
- Discrete dynamical systems.
- Algebraic geometry.
- Boolean function theory.
- Polynomial dynamical systems.
- Semigroup theory.
- Category theory.
- Operads.
- Formal language theory.
- Rewriting systems.
- Automata theory.
- Constraint programming.
- Spectral methods.
- Tensor networks.
- Computational algebra.

These are suggestions, not a checklist.

If an unexpected connection appears promising, investigate it.

# 11. Immediate Instructions

Begin by reading this document completely.

Then:

1. Inspect the current repository and available environment.
2. Identify what is already implemented.
3. Initialize missing infrastructure.
4. Establish a minimal mathematical and computational baseline.
5. Select the first research experiment.
6. Document the mathematical reasoning before implementing complicated systems.
7. Execute the experiment.
8. Record results and update the roadmap.

Do not stop after generating a project skeleton.

The goal is to prepare the environment and actually begin the mathematical exploration.

You are allowed to change the proposed architecture, research sequence, and technical direction whenever justified.

Maintain a clear record of why significant decisions were made.

---

# Final Research Objective

Explore whether cellular automata can be represented as algebraically structured dynamical systems, and whether these representations can support recursively composable descriptions of complex emergent structures.

The long-term ambition is to move from searching arbitrary cellular configurations toward constructing them from mathematically defined primitives, interfaces, and recursive expressions.

**Do not assume this ambition is achievable in full generality. Investigate the conditions under which it is achievable, establish restricted results, and generalize only when justified.**

## Computational expression extension

Recursive objects may represent terminating computations whose dependencies
need not follow the spatial layout. A closed well-typed program must decode
deterministically to a Boolean configuration, with terminating queries on
every finite window. Programs should preserve sharing and the identity of
external inputs under composition and rewriting. Constraint admission may
fail. Decoding an admitted program must remain total.

Verify totality, losslessness where an encoder is supplied, dynamics for the
supported operations, rewrite soundness, and the scope of target properties and
completeness separately. Count instruction and reference storage, parameter
bits, construction, solving, query, and output costs. A symbolic future state
and a computed future readout have separate costs. Keep finite Koopman
liftings as a theoretical baseline and continue treating size-independent
general algebraic evolution as an open research question.
[Results and scope](docs/computational-expressions.md)
