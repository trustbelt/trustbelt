//! The values ordering and billing share, and nothing else: who the customer is, the number of an
//! order and a sum of money. A crate of shared values holds `value_objects!` alone, with the
//! helper formulas over its values; each bounded context that depends on it uses them as its own.

use trustbelt_macros::value_objects;
use vstd::prelude::*;

value_objects! {
    /// Who a customer is: the number the business signed them in under, the same in every context.
    CustomerId(u64);

    /// The number of an order. Billing keeps the bill of an order under the same number.
    OrderId(u64);

    /// A sum of money, in cents.
    Money(u64) {
        const NOTHING = 0;
        const LIMIT = 100000;
    }
}

verus! {

/// Whether a sum may be charged without a person looking at it: at most the limit of one charge.
pub open spec fn within_limit(amount: Money) -> bool {
    amount <= Money::LIMIT
}

} // verus!
