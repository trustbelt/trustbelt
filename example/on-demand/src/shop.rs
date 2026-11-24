//! The shop's rows, behind the shop's port: an order and a parcel, each in a map by its number,
//! and the log of what the store was asked.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use shop_domain::{Order, OrderId, Parcel, ShopInMemory, ShopPort, ShopWorking};
use trustbelt_domain::memory::Whole;

use crate::{OnDemand, Rows};

/// What the store was asked, in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Asked {
    /// The order under this number.
    Order(u64),
    /// The parcel under this number.
    Parcel(u64),
    /// An order written.
    PutOrder(u64),
    /// A parcel written.
    PutParcel(u64),
}

/// The tables, as a database would hold them.
pub struct Tables {
    pub orders: BTreeMap<u64, Order>,
    pub parcels: BTreeMap<u64, Parcel>,
    pub asked: Vec<Asked>,
}

/// The shop's rows: a handle on the tables, which every unit of work the store opens shares.
#[derive(Clone)]
pub struct ShopRows {
    pub tables: Rc<RefCell<Tables>>,
}

impl ShopRows {
    /// Tables that hold nothing.
    pub fn new() -> Self {
        ShopRows {
            tables: Rc::new(RefCell::new(Tables {
                orders: BTreeMap::new(),
                parcels: BTreeMap::new(),
                asked: Vec::new(),
            })),
        }
    }

    /// What the store was asked since the last call, which it forgets.
    pub fn asked(&self) -> Vec<Asked> {
        std::mem::take(&mut self.tables.borrow_mut().asked)
    }
}

/// The body of each named method of the shop's port: what an adapter's author writes, and
/// nothing else.
impl ShopPort for ShopRows {
    fn order(&mut self, key: OrderId) -> Option<Order> {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::Order(key.0));
        tables.orders.get(&key.0).copied()
    }

    fn parcel(&mut self, key: OrderId) -> Option<Parcel> {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::Parcel(key.0));
        tables.parcels.get(&key.0).copied()
    }

    fn put_order(&mut self, key: OrderId, order: Order) {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::PutOrder(key.0));
        tables.orders.insert(key.0, order);
    }

    fn put_parcel(&mut self, key: OrderId, parcel: Parcel) {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::PutParcel(key.0));
        tables.parcels.insert(key.0, parcel);
    }
}

impl Rows for ShopRows {
    type Whole = ShopInMemory;

    fn whole(&self) -> ShopInMemory {
        let tables = self.tables.borrow();
        let mut whole = <ShopWorking<ShopInMemory> as Whole>::initial();
        for (number, order) in &tables.orders {
            whole.put_order(OrderId(*number), *order);
        }
        for (number, parcel) in &tables.parcels {
            whole.put_parcel(OrderId(*number), *parcel);
        }
        whole
    }
}

/// The shop's store that loads on demand, holding nothing yet.
pub type ShopStore = OnDemand<ShopWorking<ShopRows>>;

/// A store of the shop with nothing in it, as the reference starts.
pub fn store() -> ShopStore {
    OnDemand::new(ShopRows::new())
}
