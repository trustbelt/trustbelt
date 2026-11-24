# The shared values of `pair-values`

Generated from the blocks of `pair-values` by `trustbelt document`; do not edit. Text in code type is the author's, as written.

The values that two or more bounded contexts use as their own, and the helper formulas over them.

## The value objects

Every number and text of the domain has a type of its own (`value_objects!`).

| Value object | What it is | Made of | Named constants | Operations |
|---|---|---|---|---|
| `CustomerId` | Who a customer is: the number the business signed them in under, the same in every context. | a number, `u64` |  |  |
| `OrderId` | The number of an order. Billing keeps the bill of an order under the same number. | a number, `u64` |  |  |
| `Money` | A sum of money, in cents. | a number, `u64` | `NOTHING = 0`<br/>`LIMIT = 100000` |  |

## The helper formulas

A condition of a context that depends on this crate may call a formula written here by hand, a `spec fn`; what the formula says is part of the condition, and the context's document prints it too. Each is here, with its doc comment and as written.

### `within_limit`

Whether a sum may be charged without a person looking at it: at most the limit of one charge.

```rust
pub open spec fn within_limit(amount: Money) -> bool {
    amount <= Money::LIMIT
}
```
