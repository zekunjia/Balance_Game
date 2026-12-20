# Winning strategies in the even and balance games

These Lean 4 proofs show that in each game, Player 2 has **one computable winning strategy** for all sufficiently large $`k`$.

## The even game

In each round Player 1 offers a set $`R`$ of $`k`$ distinct positive integers that Player 1 has never offered before. Player 2 must choose an even integer in $`[\min R,\max R]`$ that Player 2 has never chosen before. Either player may use a number previously chosen by the other. Player 2 wins by continuing to reply forever.

In [Theorem 5.3][three], Barmpalias, Zhang and Zhan prove that Player 1 wins for $`k=3`$. They ask who wins for larger values of $`k`$.

**[Theorem E (uniform form)](Balance_Game/EvenUniform.lean#L28).** A single computable strategy wins for Player 2 for every

$$
k\ge 25\cdot 2^{100}(5^6+1)+1.
$$

One [Turing machine](Balance_Game/EvenUniform.lean#L39) computes each reply from Player 1’s previous offers and the current offer. It does not need $`k`$ as a separate input.

In particular, [Player 2 wins](Balance_Game/EvenUniform.lean#L34) for $`k=2^{119}`$. The proof does not decide $`k=4`$.

## The balance game

Fix an integer $`k\ge 1`$. The players choose numbers from $`\{0,1,2,\ldots\}`$. Initially $`A=D=\varnothing`$. In each round:

1. Player 1 chooses a number not in $`A`$ and adds it to $`A`$.
2. Player 2 passes or chooses an even number not in $`D`$ and adds it to $`D`$.

The sets may overlap. Each addition counts separately, even if the other player has already chosen the same number.

**Winning rule.** After each individual move, including Player 1’s move before Player 2 can reply, consider every $`n\ge 0`$. Look back at the additions to $`\{0,\ldots,n\}`$ in the order they were made. Ignore passes and choices greater than $`n`$. Player 1 wins immediately if, for some $`n`$, either player makes $`k+1`$ consecutive additions in this list. Player 2 wins if this never happens.

> **Remark on the corrected balance game.** We take this to be the intended rule in [BZZ, §5.1][games]. For example, if both players choose $`4`$, both moves count for $`n=4`$, even though the second leaves $`A\cup D`$ unchanged.

**[Theorem D (uniform form)](Balance_Game/Uniform.lean#L33).** A single computable strategy wins for Player 2 for every

$$
k\ge J=2^{305}+2^{152}+1.
$$

The same Turing machine computes every reply from the previous moves and Player 1’s current choice. It does not need $`k`$. The [stronger bounds](Balance_Game/Results.lean#L60) hold for every $`n`$: in the list above, Player 1 makes at most $`J`$ consecutive additions and Player 2 never makes two in a row.

## Previously proved results

For a set $`X`$, write $`X_n`$ for its first $`n`$ membership bits. Write $`C`$ for plain and $`K`$ for prefix-free Kolmogorov complexity. The three orders compare $`X`$ with $`Y`$ by requiring $`C(X_n\mid Y_n)=O(1)`$, $`C(X_n)\le C(Y_n)+O(1)`$ or $`K(X_n)\le K(Y_n)+O(1)`$, respectively.

- **[Gainless strong compression](Balance_Game/Final.lean#L74).** For every computably enumerable (c.e.) set $`X`$ there is a single c.e. set $`Y`$ such that, for $`m=\lfloor n/2\rfloor`$, both $`C(X_n\mid Y_m)`$ and $`C(Y_m\mid X_n)`$ are bounded independently of $`n`$.
- **[Least upper bounds](Balance_Game/Final.lean#L80).** Every pair of c.e. sets has a common c.e. join for all three orders, even when competing upper bounds need not be c.e.
- **[Density](Balance_Game/Final.lean#L84).** In each order, any two strictly comparable c.e. degrees have a c.e. degree strictly between them.

## Build and verify

With [Lean 4.24.0](lean-toolchain) and Lake, run the following from the repository root:

```sh
sh verify.sh
```

The [script](verify.sh) builds the library, [checks the axiom dependencies](Checks.lean) and [replays the proofs](Recheck.lean) with Lean’s kernel. See the [verification record](VERIFICATION.md). To use the library, write `import Balance_Game`.

## References

- **BZZ.** George Barmpalias, Xiaoyan Zhang and Bohua Zhan. *Compression of enumerations and gain*. Annals of Pure and Applied Logic **177**(10), 103792, 2026. [DOI](https://doi.org/10.1016/j.apal.2026.103792) · [arXiv:2304.03030v2](https://arxiv.org/abs/2304.03030v2). Section, theorem and page numbers above refer to the second arXiv version.

[games]: https://arxiv.org/pdf/2304.03030v2#page=16
[three]: https://arxiv.org/pdf/2304.03030v2#page=19
